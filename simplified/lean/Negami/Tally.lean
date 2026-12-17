import Negami.Rim
import Negami.Unbounded

namespace Negami
set_option autoImplicit false

def Bag.clear (b : Bag) : Bag := {b with repeatable := 0}

@[simp] theorem Bag.clear_zero : zero.clear = zero := rfl
@[simp] theorem Bag.clear_add (b c : Bag) : (b +. c).clear = b.clear +. c.clear := by simp [Bag.add, Bag.clear]
@[simp] theorem Bag.clear_clear (b : Bag) : b.clear.clear = b.clear := rfl

theorem Balanced.clear {b : Bag} (h : Balanced b.clear) : Balanced b := by
  have same (i : Nat) : b.clear.count i = b.count i := by unfold Bag.count; split <;> rfl
  exact ⟨by simpa only [same] using h.1,h.2⟩

theorem Balanced.add_left {b c : Bag} (h : Balanced b)
    (eq : ∀ i < 6, ∀ j < 6, c.count i = c.count j) : Balanced (b +. c) := by
  constructor
  · intro i hi j hj
    rw [Bag.count_add,Bag.count_add,h.1 i hi j hj,eq i hi j hj]
  · rw [Bag.total_add]
    intro e
    have hh := h.2 (by omega)
    simp [Bag.add,hh,Fin.ext_iff]
    change min 4 (4 + _) = 4
    omega

def record (i : Nat) (m : Bool) : Bag :=
  { (if m then letter i else zero) with corners := 1 }

@[simp] theorem record_clear (i : Nat) (m : Bool) :
    (record i m).clear = record i m := by
  cases m
  · rfl
  simp [record,Bag.clear,(one_letter i).2]

theorem record_count {i j : Nat} (m : Bool) (hi : i < 6) (hj : j < 6) :
    (record i m).count j = if m && i == j then 1 else 0 := by
  have h (b : Bag) : Bag.count {b with corners := 1} j = b.count j := by
    unfold Bag.count; split <;> rfl
  cases m
  · simp [record,zero,Bag.count]
    split <;> rfl
  · simp only [record,↓reduceIte,h,letter_count hi hj]
    simp

variable {A : Type}

def tally (w : A → Bag) : List A → Bag
| [] => zero
| i::l => w i +. tally w l

theorem tally_append (w : A → Bag) (a b : List A) :
    tally w (a++b) = tally w a +. tally w b := by
  induction a with
  | nil => simp [tally]
  | cons i t ih => simp [tally,Bag.assoc,ih]

theorem tally_perm (w : A → Bag) {a b : List A} (p : a.Perm b) :
    tally w a = tally w b := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [tally,ih]
  | swap => simp only [tally,← Bag.assoc]; rw [Bag.comm _ (w _)]
  | trans _ _ ih ih' => exact ih.trans ih'

theorem laps_balanced {f : A → A} {w : A → Bag} {x : A} {l m : List A}
    (lap : Along f x l x) (nd : l.Nodup) (n : l ≠ []) (b : Balanced (tally w l))
    (p : Along f x m x) (ne : m ≠ []) : Balanced (tally w m) := by
  obtain ⟨t,e,r⟩ := lap.lap nd p ne
  by_cases h : t = []
  · simpa [e,h] using b
  have smaller : t.length < m.length := by
    rw [e,List.length_append]
    have := List.length_pos_iff.mpr n
    omega
  have k := laps_balanced lap nd n b r h
  rw [e,tally_append]
  exact b.add_left k.1
termination_by m.length

namespace Rim
variable (Q : Rim A)

def weight (d : A) := record (Q.lab d) (Q.dot d)

theorem occurrences (u : List A) (i : Nat) (hi : i < 6) :
    (tally Q.weight u).count i = u.countP fun d => Q.dot d && Q.lab d == i := by
  induction u with
  | nil => simp [tally,Bag.count,zero]; split <;> rfl
  | cons a t ih =>
    rw [tally,Bag.count_add,weight,record_count _ (Q.small a) hi,ih,List.countP_cons,Nat.add_comm]

theorem dots_le (u : List A) : (tally Q.weight u).total ≤ u.length := by
  induction u with
  | nil => exact Nat.le_refl _
  | cons a t ih =>
    have k : (Q.weight a).total ≤ 1 := by
      cases hd : Q.dot a
      · simp [weight,hd,record,zero,Bag.total]
      · exact Nat.le_of_eq (by simp only [weight,hd,record,↓reduceIte]; exact (one_letter _).1)
    rw [tally,Bag.total_add,List.length_cons]
    omega

theorem same_count {u : List A} (hu : u ∈ Q.faces) :
    ∀ i < 6, ∀ j < 6, (tally Q.weight u).count i = (tally Q.weight u).count j := by
  intro i hi j hj
  rw [Q.occurrences _ _ hi,Q.occurrences _ _ hj,Q.balanced _ hu i hi j hj]

theorem marked {u : List A} (hu : u ∈ Q.faces) {d : A} (hd : d ∈ u)
    (m : Q.dot d = true) (i : Nat) (hi : i < 6) :
    0 < (tally Q.weight u).count i := by
  rw [Q.same_count hu i hi _ (Q.small d),Q.occurrences _ _ (Q.small d)]
  exact List.countP_pos_iff.mpr ⟨d,hd,by simp [m]⟩

theorem no_dot {d : A} (hd : Q.T d) : Q.dot d = false := by
  obtain ⟨u,hu,mem⟩ := Q.containing d
  have n := (Q.triangle_size hu mem).mp hd
  by_cases h : Q.dot d = true
  · have k := Q.marked hu mem h
    have a := k 0 (by decide)
    have b := k 1 (by decide)
    have c := k 2 (by decide)
    have e := k 3 (by decide)
    have m := Q.dots_le u
    simp only [Bag.count,Bag.total] at a b c e m
    omega
  exact Bool.eq_false_iff.mpr h

theorem full_size (u : List A) : (tally Q.weight u).corners.val = min 4 u.length := by
  induction u with
  | nil => rfl
  | cons a t ih =>
    have h : (Q.weight a).corners.val = 1 := rfl
    simp only [tally,Bag.add,h,ih,List.length_cons]
    omega

theorem nontri_balanced {u : List A} (hu : u ∈ Q.faces) (size : u.length ≠ 3) :
    Balanced (tally Q.weight u) := by
  refine ⟨Q.same_count hu,fun _ => ?_⟩
  apply Fin.ext
  rw [Q.full_size]
  have := Q.size hu
  change min 4 u.length = 4
  omega

end Rim
end Negami

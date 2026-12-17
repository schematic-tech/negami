import Negami.Cycles

namespace Negami
set_option autoImplicit false

-- The family of unions of parts identifies the partition. For
-- example, the invariant subsets of a permutation identify its orbits.
abbrev Family (X : Type) := (X → Prop) → Prop
variable {X : Type}

def Same (P : Family X) (x y : X) := ∀ U, P U → (U x ↔ U y)
def Tie (P : Family X) (x y : X) : Family X := fun U => P U ∧ (U x ↔ U y)

def Fixed (f : X → X) : Family X := fun U => ∀ x, U (f x) ↔ U x
def Joint (f g : X → X) : Family X := fun U => Fixed f U ∧ Fixed g U

variable {P Q : Family X} {x y z : X}

theorem Same.refl (P : Family X) (x : X) : Same P x x := fun _ _ => Iff.rfl
theorem Same.symm (h : Same P x y) : Same P y x := fun u hu => (h u hu).symm
theorem Same.trans (a : Same P x y) (b : Same P y z) : Same P x z :=
  fun u hu => (a u hu).trans (b u hu)

theorem Same.weaken (a : Same P x y) (h : ∀ u, Q u → P u) : Same Q x y :=
  fun u e => a u (h u e)

theorem Same.class_of (a : Same P x y) : Same P z x ↔ Same P z y :=
  ⟨fun h => h.trans a,fun h => h.trans a.symm⟩

def Saturated (P : Family X) := ∀ x, P (Same P x)
theorem saturated_fixed (f : X → X) : Saturated (Fixed f) :=
  fun _ x => Same.class_of (fun _ h => h x)
theorem saturated_joint (f g : X → X) : Saturated (Joint f g) :=
  fun _ => ⟨fun x => Same.class_of (fun _ h => h.1 x),
    fun x => Same.class_of (fun _ h => h.2 x)⟩

theorem tie_same (h : Same P x y) : Tie P x y = P := by
  funext u
  exact propext ⟨And.left,fun a => ⟨a,h u a⟩⟩

structure Representatives (P : Family X) (l : List X) : Prop where
  nodup : l.Nodup
  unique : ∀ i ∈ l, ∀ j ∈ l, Same P i j → i = j
  full : ∀ x, ∃ i ∈ l, Same P x i

variable {l r : List X}

theorem Representatives.bound (a : Representatives P l) (b : Representatives Q r)
    (coarse : ∀ u, P u → Q u) : l.length ≤ r.length := by
  let send (x : X) := (b.full x).choose
  have mem (x : X) : send x ∈ r := (b.full x).choose_spec.1
  have related (x : X) : Same P x (send x) := (b.full x).choose_spec.2.weaken coarse
  have nd : (l.map send).Nodup := by
    refine List.pairwise_map.mpr (List.Pairwise.imp_of_mem ?_ a.nodup)
    intro i j hi hj ne e
    have w := related i
    rw [show send i = send j from e] at w
    exact ne (a.unique i hi j hj (w.trans (related j).symm))
  have u := nodup_le nd (m:=r) (by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact mem i)
  simpa using u

theorem Representatives.same_length (a : Representatives P l) (b : Representatives P r) :
    l.length = r.length :=
  Nat.le_antisymm (a.bound b (fun _ h => h)) (b.bound a (fun _ h => h))

noncomputable section
open scoped Classical

def representatives (P : Family X) : List X → List X
| [] => []
| x::xs =>
  let t := representatives P xs
  if ∃ y ∈ t, Same P x y then t else x::t

theorem reps_correct (l : List X) (P : Family X) :
    let t := representatives P l
    t.Nodup ∧ (∀ i ∈ t, ∀ j ∈ t, Same P i j → i = j) ∧ (∀ x ∈ l, ∃ i ∈ t, Same P x i) := by
  induction l with
  | nil => simp [representatives]
  | cons x xs ih =>
    obtain ⟨nd,k,m⟩ := ih
    rw [representatives]
    split
    · rename_i h
      exact ⟨nd,k,fun i hi => (List.mem_cons.mp hi).elim (fun e => e.symm ▸ h) (m i)⟩
    · rename_i h
      refine ⟨List.nodup_cons.mpr ⟨fun w => h ⟨x,w,.refl _ _⟩,nd⟩,?_,?_⟩
      · intro i hi j hj eq
        rcases List.mem_cons.mp hi with rfl|p <;> rcases List.mem_cons.mp hj with rfl|q
        · rfl
        · exact False.elim (h ⟨_,q,eq⟩)
        · exact False.elim (h ⟨_,p,eq.symm⟩)
        · exact k i p j q eq
      · intro i hi
        rcases List.mem_cons.mp hi with rfl|p
        · exact ⟨_,List.mem_cons_self,.refl _ _⟩
        obtain ⟨a,h₁,h₂⟩ := m i p
        exact ⟨a,List.mem_cons_of_mem _ h₁,h₂⟩

theorem Enumeration.reps (e : Enumeration l) (P : Family X) :
    Representatives P (representatives P l) :=
  let h := reps_correct l P
  ⟨h.1,h.2.1,fun i => h.2.2 i (e.complete i)⟩

def rank (l : List X) (P : Family X) := (representatives P l).length

theorem Representatives.size (e : Enumeration l) (a : Representatives P r) :
    rank l P = r.length := (e.reps P).same_length a

theorem rank_le (e : Enumeration l) (b : ∀ u, P u → Q u) : rank l P ≤ rank l Q :=
  (e.reps P).bound (e.reps Q) b

theorem rank_eq (e : Enumeration l) (a : Enumeration r) (P : Family X) :
    rank l P = rank r P := (e.reps P).same_length (a.reps P)

theorem separate_rank (e : Enumeration l) (s : Saturated P) (n : ¬ Same P x y) :
    rank l (Tie P x y) + 1 = rank l P := by
  let t := representatives P l
  have h : Representatives P t := e.reps P
  obtain ⟨a,ha,u⟩ := h.full x
  obtain ⟨b,hb,v⟩ := h.full y
  have ab : a ≠ b := fun w => n (u.trans (w.symm ▸ v.symm))
  have sep (i : X) (hi : i ∈ t.erase b) : ¬ Same P y i := fun k =>
    (h.nodup.mem_erase_iff.mp hi).1
      (h.unique _ (List.mem_of_mem_erase hi) _ hb (k.symm.trans v))
  have old {p q : X} (h : Same P p q) : Same (Tie P x y) p q :=
    h.weaken (fun _ a => a.1)
  have drop {i j : X} (hi : i ∈ t.erase b) (eq : Same (Tie P x y) i j)
      (ne : ¬ Same P x i) : Same P i j := by
    exact (eq (Same P i) ⟨s _,⟨fun k => False.elim (ne k.symm),
      fun k => False.elim (sep _ hi k.symm)⟩⟩).mp (.refl _ _)
  have r : Representatives (Tie P x y) (t.erase b) := by
    refine ⟨h.nodup.erase _,?_,?_⟩
    · intro i hi j hj eq
      refine h.unique i (List.mem_of_mem_erase hi) j (List.mem_of_mem_erase hj) ?_
      by_cases r : Same P x i
      · by_cases k : Same P x j
        · exact r.symm.trans k
        exact (drop hj eq.symm k).symm
      exact drop hi eq r
    · intro i
      obtain ⟨j,mem,k⟩ := h.full i
      by_cases m : j = b
      · subst j
        have join : Same (Tie P x y) y x := fun _ w => w.2.symm
        exact ⟨a,(List.mem_erase_of_ne ab).mpr ha,
          (old (k.trans v.symm)).trans (join.trans (old u))⟩
      exact ⟨j,(List.mem_erase_of_ne m).mpr mem,old k⟩
  rw [r.size e,h.size e,List.length_erase_of_mem hb]
  have nz := List.length_pos_iff.mpr (List.ne_nil_of_mem hb)
  omega

end
end Negami

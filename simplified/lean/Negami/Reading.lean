import Negami.Tally

namespace Negami
set_option autoImplicit false

theorem opp_of {i j : Nat} (hi : i < 6) (hj : j < 6)
    (same : i/2 = j/2) (diff : i ≠ j) : opposite i = j := by
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [opposite] <;> omega

@[simp] theorem opp_opp (i : Nat) : opposite (opposite i) = i := by simp [opposite,Nat.xor_assoc]

theorem different_opp {i : Nat} (hi : i < 6) : opposite i ≠ i := by
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

namespace Rim
variable {A : Type} (Q : Rim A)

structure Square (v a b c d : Nat) : Prop where
  bounds : v < 6 ∧ a < 6 ∧ b < 6 ∧ c < 6 ∧ d < 6
  parts : v / 2 ≠ a / 2 ∧ v / 2 ≠ b / 2 ∧ v / 2 ≠ c / 2 ∧ v / 2 ≠ d / 2
  distinct : a ≠ b ∧ b ≠ c ∧ c ≠ d ∧ d ≠ a ∧ a ≠ c ∧ b ≠ d

theorem square (i : A) :
    Square (Q.lab i) (Q.n i) (Q.n (Q.r i)) (Q.n (Q.h i)) (Q.n (Q.l i)) := by
  have h (x : A) : Q.n x < 6 := Q.small (Q.e x)
  refine ⟨⟨Q.small i,h _,h _,h _,h _⟩,⟨Q.parts i,?_,?_,?_⟩,
    ⟨Q.beside i,Q.beside (Q.r i),Q.beside (Q.h i),?_,Q.across i,Q.across (Q.r i)⟩⟩
  · simpa using Q.parts (Q.r i)
  · simpa using Q.parts (Q.h i)
  · simpa using Q.parts (Q.l i)
  · simpa using Q.beside (Q.l i)

theorem Square.basic {v a b c d : Nat} (s : Square v a b c d) :
    (a/2 = b/2 ↔ c/2 = d/2) ∧ (a/2 = b/2 → b/2 ≠ c/2 ∧ a/2 ≠ c/2) ∧
    (a/2 ≠ b/2 → (b/2 = c/2 → a/2 = d/2) ∧ (b/2 ≠ c/2 → a/2 = c/2)) := by
  obtain ⟨⟨_,_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_,_,_⟩⟩ := s
  omega

def bent (i : A) := decide (Q.n i / 2 = Q.n (Q.r i) / 2)

theorem bent_iff (i : A) : Q.bent i = true ↔ Q.n i/2 = Q.n (Q.r i)/2 := decide_eq_true_iff
theorem plain_iff (i : A) : Q.bent i = false ↔ Q.n i/2 ≠ Q.n (Q.r i)/2 := decide_eq_false_iff_not

@[simp] theorem bent_h (i : A) : Q.bent (Q.h i) = Q.bent i := by
  apply Bool.eq_iff_iff.mpr
  rw [Q.bent_iff,Q.bent_iff]
  exact (Q.square i).basic.1.symm

@[simp] theorem bent_l (i : A) : Q.bent (Q.l i) = Q.bent (Q.r i) := Q.bent_h (Q.r i)

theorem bent_next {i : A} (h : Q.bent i = true) : Q.bent (Q.r i) = false :=
  (Q.plain_iff _).mpr (((Q.square i).basic.2.1 ((Q.bent_iff i).mp h)).1)

theorem triangle_plain {i : A} (t : Q.T i) : Q.bent i = false := by
  apply (Q.plain_iff i).mpr
  have b := Q.parts (Q.r (Q.f i))
  change Q.lab (Q.r (Q.f i)) / 2 ≠ Q.n (Q.r (Q.f i)) / 2 at b
  rw [lab_r,lab_f,Q.third t,n_e,lab_l] at b
  exact Ne.symm b

-- Completing the frame at a bend by the label opposite the
-- predecessor of its first ray gives alternating corner signs.
def enter (i : A) : Frame :=
  ⟨Q.n i,Q.lab i,if Q.bent i then Q.n (Q.h i) else Q.n (Q.r i)⟩

def leave (i : A) : Frame :=
  if Q.bent i then (Q.enter i).bend else (Q.enter i).straight

theorem enter_ok (i : A) : Q.enter i ∈ frames := by
  have s := Q.square i
  rw [mem_frames_iff]
  simp only [Frame.valid,enter]
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := s.bounds
  obtain ⟨a,b,c,_⟩ := s.parts
  split
  · rename_i h
    exact ⟨h₂,h₁,h₄,Ne.symm a,c,(s.basic.2.1 ((Q.bent_iff _).mp h)).2⟩
  · rename_i h
    exact ⟨h₂,h₁,h₃,Ne.symm a,b,mt (Q.bent_iff _).mpr h⟩

theorem leave_ok (i : A) : Q.leave i ∈ frames := by
  unfold leave
  split
  · exact bend_mem (Q.enter_ok i)
  · exact straight_mem (Q.enter_ok i)

theorem departure (i : A) : Q.leave i =
    ⟨Q.lab i,Q.n (Q.r i),opposite (Q.enter (Q.r i)).c⟩ := by
  have s := Q.square i
  obtain ⟨_,ha,hb,hc,hd⟩ := s.bounds
  cases u : Q.bent i
  · have k := s.basic.2.2 ((Q.plain_iff _).mp u)
    cases v : Q.bent (Q.r i)
    · have eq := opp_of ha hc (k.2 ((Q.plain_iff _).mp v)) s.distinct.2.2.2.2.1
      simp [leave,u,v,enter,Frame.straight,← eq]
    · have eq := opp_of ha hd (k.1 ((Q.bent_iff _).mp v)) (Ne.symm s.distinct.2.2.2.1)
      simp [leave,u,v,enter,Frame.straight,← eq]
  · have eq := opp_of ha hb ((Q.bent_iff _).mp u) s.distinct.1
    simp [leave,u,Q.bent_next u,enter,Frame.bend,eq]

def change (i : A) : Bool := decide ((Q.leave (Q.l i)).c ≠ (Q.enter (Q.e i)).c)

@[simp] theorem change_e (i : A) : Q.change (Q.e i) = Q.change i := by
  simp only [change,Q.departure,Q.rl,Q.ee]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_iff,ne_eq]
  have h (a b : Nat) : opposite a = b ↔ opposite b = a :=
    ⟨fun e => by rw [← e,opp_opp],fun e => by rw [← e,opp_opp]⟩
  exact not_congr (h _ _)

theorem cross (i : A) :
    (if Q.change i then (Q.leave (Q.l i)).switched else Q.leave (Q.l i)) =
      Q.enter (Q.e i) := by
  have a := mem_frames_iff.mp (Q.leave_ok (Q.l i))
  have b := mem_frames_iff.mp (Q.enter_ok (Q.e i))
  rw [Q.departure,lab_l,rl] at a ⊢
  have u : (Q.enter (Q.e i)).a = Q.lab i := Q.n_e i
  have v : (Q.enter (Q.e i)).b = Q.n i := rfl
  rw [Frame.valid] at a b
  rw [u,v] at b
  dsimp only at a
  simp only [change,Q.departure,lab_l,rl]
  split
  · rename_i k
    have eq := opp_of a.2.2.1 b.2.2.1 (by omega) (of_decide_eq_true k)
    rw [Frame.switched]
    simp only [eq]
    rw [← u,← v]
  · rename_i k
    simp only [decide_eq_true_iff, ne_eq, Decidable.not_not] at k
    rw [k,← u,← v]

theorem no_change {i : A} (t : Q.T i) : Q.change i = false := by
  have a : Q.T (Q.l (Q.e i)) := (Q.tle i).mpr t
  rw [← Q.change_e i]
  have h : Q.n (Q.l (Q.e i)) = Q.n (Q.r i) := by
    rw [n,← Q.third t,lab_r,lab_f]
  simp [change,leave,Q.triangle_plain a,Q.triangle_plain t,enter,Frame.straight,h]

end Rim
end Negami

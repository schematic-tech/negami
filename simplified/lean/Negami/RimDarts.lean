import Negami.Apex

namespace Negami.Apex
set_option autoImplicit false
noncomputable section
open scoped Classical
variable {A : Type} (G : Apex A)

def live (d : A) := G.lab d < 6 ∧ G.nbr d < 6
abbrev Dart := {d : A // G.live d}
def cut (d : A) := if G.live d then G.e d else d

theorem some_rim : ∃ d, G.lab d < 6 := by
  have p := G.parts G.point
  have a := G.small G.point
  have b : G.nbr G.point < 7 := G.small (G.e G.point)
  by_cases h : G.lab G.point < 6
  · exact ⟨_,h⟩
  · exact ⟨G.e G.point,show G.nbr G.point < 6 by omega⟩

@[simp] theorem live_e (d : A) : G.live (G.e d) ↔ G.live d := by
  simp only [live,Cover.nbr_e]
  exact and_comm

theorem cut_edges : Restriction G.cut G.e := by
  constructor
  · intro i
    by_cases h : G.live i <;> simp [cut,h]
  · intro i
    unfold cut
    split <;> simp

theorem rest : Sphere G.darts G.r G.cut ∧
    ∀ w, Circulation G.darts G.r G.e w → ZeroFlux G.darts G.r G.cut w :=
  delete_edges G.finite G.rot G.rev G.plane G.cut_edges

theorem distinct (i : A) : G.e i ≠ i :=
  fun h => G.parts i (by rw [Cover.nbr,h])

theorem distinct_next {i : A} (a : G.lab i < 6) : G.nbr i ≠ G.nbr (G.r i) :=
  fun h => (List.nodup_cons.mp (G.cycle_five a).2.2.2).1 (by simp [h])

theorem marked_next {i : A} (a : G.lab i < 6) (k : ¬ G.live i) :
    G.nbr i = 6 ∧ G.live (G.r i) := by
  have b : G.nbr i < 7 := G.small _
  have c : G.nbr (G.r i) < 7 := G.small _
  have d := G.distinct_next a
  unfold live at *
  rw [Cover.lab_r]
  omega

theorem has_live : ∃ d, G.live d := by
  obtain ⟨x,h⟩ := G.some_rim
  by_cases k : G.live x
  · exact ⟨x,k⟩
  exact ⟨_,(G.marked_next h k).2⟩

def skip (i : A) := if G.nbr (G.r i) = 6 then G.r (G.r i) else G.r i

theorem next_live {i : A} (a : G.lab i < 6) : G.live (G.skip i) := by
  have k := G.distinct_next (i:=G.r i) (by simpa using a)
  have h : G.nbr (G.r i) < 7 := G.small _
  have b : G.nbr (G.r (G.r i)) < 7 := G.small _
  unfold skip live
  split <;> simp only [Cover.lab_r] <;> omega

def rot (i : G.Dart) : G.Dart := ⟨G.skip i.val,G.next_live i.property.1⟩
def rev (i : G.Dart) : G.Dart := ⟨G.e i.val,(G.live_e _).mpr i.property⟩
def step (i : G.Dart) : G.Dart := G.rev (G.rot i)
def dot (i : G.Dart) := decide (G.nbr (G.r i.val) = 6)
def label (i : G.Dart) := G.lab i.val
def other (i : G.Dart) := G.nbr i.val

@[simp] theorem label_rot (i : G.Dart) : G.label (G.rot i) = G.label i := by
  simp only [label,rot,skip]
  split <;> simp

@[simp] theorem rev_rev (i : G.Dart) : G.rev (G.rev i) = i := Subtype.ext (G.ee _)

theorem local_order (u : G.Dart) :
    G.rot (G.rot (G.rot (G.rot u))) = u ∧
    (G.dot u).toNat + (G.dot (G.rot u)).toNat + (G.dot (G.rot (G.rot u))).toNat +
      (G.dot (G.rot (G.rot (G.rot u)))).toNat = 1 ∧
    [G.other u,G.other (G.rot u),G.other (G.rot (G.rot u)),
      G.other (G.rot (G.rot (G.rot u)))].Nodup := by
  rcases u with ⟨i,h⟩
  have a := h.2
  obtain ⟨eq,_,m,n⟩ := G.cycle_five h.1
  let a1 := G.nbr (G.r i)
  let a2 := G.nbr (G.r (G.r i))
  let a3 := G.nbr (G.r (G.r (G.r i)))
  let a4 := G.nbr (G.r (G.r (G.r (G.r i))))
  have one : (a1=6 ∧ a2≠6 ∧ a3≠6 ∧ a4≠6) ∨
      (a1≠6 ∧ a2=6 ∧ a3≠6 ∧ a4≠6) ∨
      (a1≠6 ∧ a2≠6 ∧ a3=6 ∧ a4≠6) ∨ (a1≠6 ∧ a2≠6 ∧ a3≠6 ∧ a4=6) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,List.nodup_cons,List.nodup_nil,
      and_true] at m n
    unfold a1 a2 a3 a4
    grind
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,
    or_false,List.nodup_nil,and_true,not_or] at n
  simp only [Subtype.ext_iff,rot,dot,other]
  unfold a1 a2 a3 a4 at one
  rcases one with ⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩ <;>
    simp [skip,a,b,c,d,eq] <;> grind

theorem rot_inj : Function.Injective G.rot := by
  intro i j e
  rw [← (G.local_order i).1,← (G.local_order j).1,e]

theorem step_inj : Function.Injective G.step :=
  fun _ _ t => G.rot_inj (injective_of_twice G.rev_rev t)

end
end Negami.Apex

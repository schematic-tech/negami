import Negami.Card

namespace Negami
set_option autoImplicit false

theorem same_map {A B : Type} {f : A → B} {p : A → A} {q : B → B}
    (step : ∀ i, Same (Fixed q) (f (p i)) (f i))
    (i j : A) (k : Same (Fixed p) i j) : Same (Fixed q) (f i) (f j) :=
  fun u h => k (fun i => u (f i)) (fun a => step a u h)

namespace Apex
noncomputable section
open scoped Classical
variable {A : Type} (G : Apex A)

def pieces := representatives (Joint G.r G.cut) G.darts
def apices := picked G.pieces (fun d => G.lab d = 6)

theorem at_top : Joint G.r G.cut (fun i => G.lab i = 6) := by
  refine ⟨fun d => by simp, ?_⟩
  intro i
  by_cases w : G.live i
  · have a := w.1
    have b := w.2
    simp only [cut,w,↓reduceIte]
    change G.nbr i = 6 ↔ G.lab i = 6
    omega
  simp [cut,w]

theorem extra_component : G.apices.length + 1 ≤ rank G.darts (Joint G.r G.cut) := by
  obtain ⟨d,h⟩ := G.some_rim
  obtain ⟨i,hi,s⟩ := (G.finite.reps (Joint G.r G.cut)).full d
  have m : i ∈ picked G.pieces (fun d => G.lab d ≠ 6) :=
    mem_picked.mpr ⟨hi,fun e => (Nat.ne_of_lt h) ((s _ G.at_top).mpr e)⟩
  have p := List.length_pos_iff.mpr (List.ne_nil_of_mem m)
  have q := picked_length G.pieces (fun d => G.lab d = 6)
  change G.apices.length + (picked G.pieces (fun d => G.lab d ≠ 6)).length =
    rank G.darts (Joint G.r G.cut) at q
  omega

theorem missing {d : A} (h : G.lab d = 6) : ¬G.live d := fun k => (Nat.ne_of_lt k.1) h

theorem top_class {p : A → A} (same : ∀ i, G.lab i = 6 → p i = G.r i)
    {i : A} (top : G.lab i = 6) : ∃ k ∈ G.apices, Same (Fixed p) i k := by
  obtain ⟨a,ha,w⟩ := (G.finite.reps (Joint G.r G.cut)).full i
  have t := (w _ G.at_top).mp top
  refine ⟨a,mem_picked.mpr ⟨ha,t⟩,?_⟩
  intro u h
  have ok : Joint G.r G.cut (fun x => G.lab x = 6 ∧ u x) := by
    constructor
    · intro d
      by_cases k : G.lab d = 6
      · have v := h d
        rw [same d k] at v
        simp [k,v]
      simp [k]
    · intro d
      by_cases k : G.lab d = 6
      · simp [cut,G.missing k]
      have v : G.lab (G.cut d) ≠ 6 := mt (G.at_top.2 d).mp k
      simp [k,v]
  simpa [top,t] using w _ ok

theorem compare {xs : List G.Dart} (enum : Enumeration xs)
    (p : A → A) (q : G.Dart → G.Dart)
    (top : ∀ i, G.lab i = 6 → p i = G.r i)
    (hit : ∀ i, G.lab i < 6 → ¬G.live i → G.live (p i))
    (pass : ∀ i, Same (Fixed p) (q i).val i.val) :
    rank G.darts (Fixed p) ≤ rank xs (Fixed q) + G.apices.length := by
  refine comparison_rank G.finite enum (f:=Subtype.val) (same_map pass) ?_
  intro i
  by_cases h : G.lab i = 6
  · exact .inr (G.top_class top h)
  left
  by_cases hi : G.live i
  · exact ⟨⟨i,hi⟩,Same.refl _ _⟩
  have s := G.small i
  exact ⟨⟨p i,hit i (by omega) hi⟩,(Same.step p i).symm⟩

theorem r_bound {xs : List G.Dart} (enum : Enumeration xs) :
    rank G.darts (Fixed G.r) ≤ rank xs (Fixed G.rot) + G.apices.length := by
  refine G.compare enum _ _ (fun _ _ => rfl) (fun _ a b => (G.marked_next a b).2) ?_
  intro i
  simp only [rot,skip]
  split
  · exact (Same.step G.r _).trans (Same.step G.r _)
  · exact Same.step G.r _

theorem next_face (i : G.Dart) :
    (G.step i).val = G.cut (G.skip i.val) := by
  exact (ite_eq_left (G.next_live i.property.1) : G.cut (G.skip i.val) = _).symm

theorem f_bound {xs : List G.Dart} (enum : Enumeration xs) :
    rank G.darts (Fixed (G.cut ∘ G.r)) ≤ rank xs (Fixed G.step) + G.apices.length := by
  refine G.compare enum _ _ ?_ ?_ ?_
  · intro i h
    have n : ¬ G.live (G.r i) := G.missing (by simpa using h)
    simp [cut,n]
  · intro i h n
    have v := (G.marked_next h n).2
    simp [cut,v]
  · intro i
    rw [G.next_face,skip]
    split
    · rename_i h
      have v : ¬ G.live (G.r i.val) := fun k => (Nat.ne_of_lt k.2) h
      have m : (G.cut ∘ G.r) i.val = G.r i.val := by simp [cut,v]
      have w := (Same.step (G.cut ∘ G.r) (G.r i.val))
      exact w.trans (m ▸ Same.step (G.cut ∘ G.r) i.val)
    exact Same.step (G.cut ∘ G.r) i.val

theorem e_bound {xs : List G.Dart} (enum : Enumeration xs) :
    rank G.darts (Fixed G.cut) + xs.length ≤ rank xs (Fixed G.rev) + G.darts.length := by
  have map (i : G.Dart) : Same (Fixed G.cut) (G.rev i).val i.val := by
    have h := Same.step G.cut i.val
    rw [show G.cut i.val = G.e i.val from ite_eq_left i.property] at h
    exact h
  have q : rank G.darts (Fixed G.cut) ≤
      rank xs (Fixed G.rev) + (picked G.darts (fun i => ¬G.live i)).length := by
    refine comparison_rank G.finite enum (f:=Subtype.val) (same_map map) ?_
    intro i
    by_cases h : G.live i
    · exact .inl ⟨⟨i,h⟩,Same.refl _ _⟩
    exact .inr ⟨i,mem_picked.mpr ⟨G.finite.complete _,h⟩,Same.refl _ _⟩
  have l := (typed_sublist G.finite enum).length_eq
  rw [List.length_map] at l
  have := picked_length G.darts G.live
  omega

theorem rim_bound {xs : List G.Dart} (enum : Enumeration xs) :
    xs.length + 8 ≤ 4 * rank xs (Fixed G.step) := by
  have v : 4 * rank xs (Fixed G.rot) = xs.length := by
    apply fixed_four enum G.rot_inj (fun i => (G.local_order i).1)
    intro i
    have nd : ([i,G.rot i,G.rot (G.rot i),G.rot (G.rot (G.rot i))].map G.other).Nodup :=
      (G.local_order i).2.2
    exact List.Pairwise.imp (fun h eq => h (congrArg _ eq)) (List.pairwise_map.mp nd)
  have k := fixed_pairs enum G.rev_rev (fun i h => G.distinct _ (congrArg Subtype.val h))
  have e := G.rest.1
  unfold Sphere at e
  have b := G.r_bound enum
  have c := G.e_bound enum
  have f := G.f_bound enum
  have a := G.extra_component
  omega

end
end Apex
end Negami

import Negami.Partitions

namespace Negami
set_option autoImplicit false
variable {A : Type} {p : A → A} {x y : A} {l : List A} {fs : List (List A)}

theorem Fixed.const {u : A → Prop} (k : Fixed p u) (h : Circuit p l)
    (a : x ∈ l) (b : y ∈ l) : u x ↔ u y :=
  ⟨fun w => h.all_from a w (fun i hi => (k i).mpr hi) _ b,
   fun w => h.all_from b w (fun i hi => (k i).mpr hi) _ a⟩

theorem Circuit.together (h : Circuit p l) (a : x ∈ l) (b : y ∈ l) :
    Same (Fixed p) x y :=
  fun _ k => k.const h a b

theorem Circuit.fixed (h : Circuit p l) (inj : Function.Injective p) (nd : l.Nodup) :
    Fixed p (fun i => i ∈ l) := fun _ => ⟨h.prev inj nd,h.next⟩

theorem Circuit.eq_orbit (h : Circuit p l) (inj : Function.Injective p) (nd : l.Nodup)
    (hx : x ∈ l) : Same (Fixed p) x y ↔ y ∈ l :=
  ⟨fun eq => (eq _ (h.fixed inj nd)).mp hx, fun hy => h.together hx hy⟩

theorem Same.step (p : A → A) (i : A) : Same (Fixed p) (p i) i := fun _ h => h i

theorem same_all {P : Family A} {s : List A} (e : Enumeration s) (i : A)
    (p : ∀ x y, Same P x y) : rank s P = 1 := by
  have r : Representatives P [i] := by
    refine ⟨by simp,?_,fun _ => ⟨i,by simp,p _ _⟩⟩
    simp
  exact r.size e

theorem rank_orbits (inj : Function.Injective p)
    (e : Enumeration fs.flatten) (cir : ∀ t ∈ fs, Circuit p t) :
    rank fs.flatten (Fixed p) = fs.length := by
  by_cases a : ∃ x : A, True
  · obtain ⟨d,_⟩ := a
    let head (l : List A) := l.headD d
    have mem (t : List A) (ht : t ∈ fs) : head t ∈ t := by
      have n := (cir t ht).ne
      cases t
      · contradiction
      simp [head]
    obtain ⟨nd,apart⟩ := List.pairwise_flatten.mp e.nd
    have h : Representatives (Fixed p) (fs.map head) := by
      have eq : ∀ i ∈ fs, ∀ j ∈ fs, ∀ x ∈ i, ∀ y ∈ j, Same (Fixed p) x y → i = j := by
        intro i hi j hj x hx y hy v
        have u := ((cir i hi).eq_orbit inj (nd i hi) hx).mp v
        have separated : ∀ i ∈ fs, ∀ j ∈ fs, y ∈ i → y ∈ j → i = j := by
          clear hi hj hx hy u nd cir e mem x v
          induction fs with
          | nil => simp
          | cons l t ih =>
            obtain ⟨n,tail⟩ := List.pairwise_cons.mp apart
            intro a ha b hb p q
            rcases List.mem_cons.mp ha with rfl|ka <;> rcases List.mem_cons.mp hb with rfl|kb
            · rfl
            · exact False.elim (n b kb _ p _ q rfl)
            · exact False.elim (n a ka _ q _ p rfl)
            · exact ih tail _ ka _ kb p q
        exact separated _ hi _ hj u hy
      refine ⟨List.pairwise_map.mpr (List.Pairwise.imp_of_mem (fun i j k => k _ (mem _ i) _ (mem _ j)) apart),
        ?_,?_⟩
      · intro x hx y hy v
        obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
        exact congrArg head (eq i hi j hj _ (mem i hi) _ (mem j hj) v)
      · intro x
        obtain ⟨i,hi,hx⟩ := List.mem_flatten.mp (e.complete x)
        exact ⟨head i,List.mem_map.mpr ⟨i,hi,rfl⟩,(cir i hi).together hx (mem i hi)⟩
    rw [h.size e,List.length_map]
  have emp : fs = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro t ht
    obtain ⟨u,_⟩ := (cir t ht).closed
    exact a ⟨u,trivial⟩
  subst fs
  rfl

theorem Enumeration.orbits (e : Enumeration l) (inj : Function.Injective p) :
    ∃ fs : List (List A), fs.flatten.Perm l ∧ (∀ t ∈ fs, Circuit p t) ∧
      rank l (Fixed p) = fs.length := by
  obtain ⟨ls,q,w⟩ := circuits inj e.nd (fun _ _ => e.complete _)
  have k : Enumeration ls.flatten :=
    ⟨e.nd.perm q.symm,fun i => q.mem_iff.mpr (e.complete i)⟩
  exact ⟨ls,q,w,(rank_eq e k _).trans (rank_orbits inj k w)⟩

end Negami

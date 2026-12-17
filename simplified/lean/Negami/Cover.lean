import Negami.Currents

namespace Negami
set_option autoImplicit false

/-- A labeled rotation system. The vertices upstairs are the cycles of
r. The neighbor map is required to be one-to-one and onto at each
vertex. No transitivity or regularity of the covering is required. -/
structure Cover {V : Type} (H : V → V → Prop) (A : Type) where
  darts : List A
  finite : Enumeration darts
  point : A
  r : A → A
  e : A → A
  lab : A → V
  rot : Function.Injective r
  rev : ∀ d, e (e d) = d
  constant : ∀ d, lab (r d) = lab d
  edge : ∀ d, H (lab d) (lab (e d))
  unique : ∀ d b, Same (Fixed r) d b → lab (e d) = lab (e b) → d = b
  lift : ∀ d i, H (lab d) i → ∃ b, Same (Fixed r) d b ∧ lab (e b) = i
  plane : Sphere darts r e

theorem perm_of_nodup {V : Type} {l k : List V}
    (a : l.Nodup) (b : k.Nodup) (both : ∀ i, i ∈ l ↔ i ∈ k) : l.Perm k :=
  nodup_perm a (fun i => (both i).mp) (nodup_le b (fun i => (both i).mpr))

namespace Cover
variable {V A : Type} {H : V → V → Prop} (G : Cover H A)

def nbr (d : A) := G.lab (G.e d)

@[simp] theorem ee (d : A) : G.e (G.e d) = d := G.rev _
@[simp] theorem lab_r (d : A) : G.lab (G.r d) = G.lab d := G.constant _
@[simp] theorem nbr_e (d : A) : G.nbr (G.e d) = G.lab d := congrArg G.lab (G.rev d)

theorem same_label {d b : A} (h : Same (Fixed G.r) d b) : G.lab d = G.lab b :=
  (h (fun i => G.lab d = G.lab i) (by intro i; simp)).mp rfl

theorem neighbours {l : List A} (p : Circuit G.r l) (nd : l.Nodup)
    {d : A} (h : d ∈ l) : (l.map G.nbr).Nodup ∧
      ∀ i, i ∈ l.map G.nbr ↔ H (G.lab d) i := by
  constructor
  · exact List.pairwise_map.mpr (List.Pairwise.imp_of_mem
      (fun i j ne eq => ne (G.unique _ _ (p.together i j) eq)) nd)
  intro i
  constructor
  · intro a
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp a
    rw [G.same_label (p.together h hb)]
    exact G.edge b
  · intro a
    obtain ⟨b,u,eq⟩ := G.lift d i a
    exact List.mem_map.mpr ⟨b,(p.eq_orbit G.rot nd h).mp u,eq⟩

theorem orbit (d : A) : ∃ l : List A, Circuit G.r l ∧ l.Nodup ∧ d ∈ l := by
  obtain ⟨ls,p,h,_⟩ := G.finite.orbits G.rot
  obtain ⟨l,hl,hd⟩ := List.mem_flatten.mp (p.mem_iff.mpr (G.finite.complete d))
  exact ⟨l,h l hl,(List.pairwise_flatten.mp (G.finite.nd.perm p.symm)).1 _ hl,hd⟩

-- An antisymmetric charge with zero sum at each base vertex pulls
-- back to a circulation on every finite cover.
theorem pullback (charge : V → V → Int)
    (anti : ∀ i j, H i j → charge j i = -charge i j)
    (zero : ∀ i l, l.Nodup → (∀ j, j ∈ l ↔ H i j) → total l (charge i) = 0) :
    Circulation G.darts G.r G.e (fun d => charge (G.lab d) (G.nbr d)) := by
  constructor
  · intro d
    rw [nbr_e]
    exact anti _ _ (G.edge d)
  · intro S h
    refine total_from_orbits G.finite G.rot ?_ h
    intro t p nd
    obtain ⟨d,a⟩ := List.exists_mem_of_ne_nil t p.ne
    obtain ⟨u,b⟩ := G.neighbours p nd a
    have z := zero _ _ u b
    have eq : total t (fun x => charge (G.lab x) (G.nbr x)) =
        total t (fun x => charge (G.lab d) (G.nbr x)) :=
      total_congr fun i hi => by rw [G.same_label (p.together hi a)]
    rw [eq]
    simpa only [total,List.map_map,Function.comp_def] using z

end Cover
end Negami

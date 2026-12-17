import Negami.Deletion

namespace Negami
set_option autoImplicit false
variable {V W : Type}

theorem enumeration_prod {l : List V} {m : List W} (a : Enumeration l) (b : Enumeration m) :
    Enumeration (l.flatMap fun i => m.map (Prod.mk i)) := by
  constructor
  · apply List.pairwise_flatMap.mpr
    refine ⟨fun _ _ => nodup_map b.nd (fun _ _ h => (Prod.mk.inj h).2),
      List.Pairwise.imp ?_ a.nd⟩
    intro i j ne x hx y hy eq
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hy
    exact ne (Prod.mk.inj eq).1
  · rintro ⟨i,j⟩
    exact List.mem_flatMap.mpr ⟨i,a.complete _,List.mem_map.mpr ⟨j,b.complete _,rfl⟩⟩

/-- A finite simple graph on the type V. -/
structure Graph (V : Type) where
  adj : V → V → Prop
  symm : ∀ {i j}, adj i j → adj j i
  no_loop : ∀ i, ¬adj i i
  finite : ∃ l : List V, Enumeration l

namespace Graph
variable (G : Graph V)

abbrev Dart := {d : V × V // G.adj d.1 d.2}
def rev (d : G.Dart) : G.Dart := ⟨(d.val.2,d.val.1),G.symm d.property⟩
@[simp] theorem rev_rev (d : G.Dart) : G.rev (G.rev d) = d := rfl
theorem distinct (d : G.Dart) : G.rev d ≠ d := by
  intro h
  have k : d.val.2 = d.val.1 := congrArg (fun x : G.Dart => x.val.1) h
  have a := d.property
  rw [k] at a
  exact G.no_loop _ a

theorem finite_darts : ∃ l, Enumeration (A:=G.Dart) l := by
  obtain ⟨l,e⟩ := G.finite
  obtain ⟨t,h,_⟩ := (enumeration_prod e e).select (fun i => G.adj i.1 i.2)
  exact ⟨t,h⟩

/-- One cyclic order on the outward edge ends at each nonisolated vertex. -/
structure Rotation (r : G.Dart → G.Dart) : Prop where
  perm : Function.Injective r
  star : ∀ d c : G.Dart, Same (Fixed r) d c ↔ d.val.1 = c.val.1

/-- The orientable rotation-system definition of planarity. The
Euler equality counts components separately. Isolated vertices can
be omitted since they add no darts. -/
def Planar : Prop := ∃ (r : G.Dart → G.Dart) (l : List G.Dart),
    G.Rotation r ∧ Enumeration l ∧ Sphere l r G.rev

def Connected : Prop :=
  Nonempty V ∧ ∀ S : V → Prop, (∀ i j, G.adj i j → S i → S j) → ∀ i j, S i → S j

/-- A surjection which induces a bijection at each open neighborhood. -/
structure Covers (B : Graph W) (p : V → W) : Prop where
  onto : Function.Surjective p
  edges : ∀ {i j}, G.adj i j → B.adj (p i) (p j)
  injective : ∀ {v i j}, G.adj v i → G.adj v j → p i = p j → i = j
  surjective : ∀ v b, B.adj (p v) b → ∃ j, G.adj v j ∧ p j = b

def HasPlanarCover : Prop :=
  ∃ (U : Type) (P : Graph U) (p : U → V), P.Covers G p ∧ P.Planar

theorem Covers.rotation {G : Graph V} {B : Graph W} {p : V → W}
    (h : G.Covers B p) (plane : G.Planar) (d : G.Dart) :
    Nonempty (Cover B.adj G.Dart) := by
  obtain ⟨r,l,o,e,s⟩ := plane
  refine ⟨⟨l,e,d,r,G.rev,(fun i => p i.val.1),o.perm,G.rev_rev,?_,?_,?_,?_,s⟩⟩
  · exact fun i => congrArg p ((o.star _ _).mp (Same.step r i))
  · exact fun i => h.edges i.property
  · intro i j same eq
    have a := (o.star i j).mp same
    have b := j.property
    rw [← a] at b
    exact Subtype.ext (Prod.ext a (h.injective i.property b eq))
  · intro i b k
    obtain ⟨j,hj,hb⟩ := h.surjective _ _ k
    exact ⟨⟨(_,j),hj⟩,(o.star _ _).mpr rfl,hb⟩

end Graph

/-- The graph on 0,...,6 with parts 01, 23, 45, 6. -/
def octahedronWithApex : Graph (Fin 7) where
  adj i j := i.val / 2 ≠ j.val / 2
  symm := fun h => Ne.symm h
  no_loop := fun _ h => h rfl
  finite := ⟨List.finRange 7,List.nodup_finRange 7,List.mem_finRange⟩

theorem to_apex (h : octahedronWithApex.HasPlanarCover) :
    ∃ A : Type, Nonempty (Apex A) := by
  obtain ⟨U,P,p,c,planar⟩ := h
  obtain ⟨v,hv⟩ := c.onto 0
  obtain ⟨j,hj,_⟩ := c.surjective v 6 (by rw [hv]; change (0:Nat) / 2 ≠ 6 / 2; decide)
  obtain ⟨g⟩ := c.rotation planar ⟨(v,j),hj⟩
  refine ⟨P.Dart,⟨⟨g.darts,g.finite,g.point,g.r,g.e,(fun i => (g.lab i).val),
    g.rot,g.rev,fun i => congrArg Fin.val (g.constant i),
    fun i => ⟨(g.lab _).isLt,(g.lab _).isLt,g.edge i⟩,?_,?_,g.plane⟩⟩⟩
  · exact fun d b s eq => g.unique d b s (Fin.ext eq)
  · intro d i a
    obtain ⟨b,h,eq⟩ := g.lift d ⟨i,a.2.1⟩ a.2.2
    exact ⟨b,h,congrArg Fin.val eq⟩

end Negami

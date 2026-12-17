import Negami.Initial

namespace Negami
set_option autoImplicit false

abbrev Column := Nat × Nat
abbrev Rule := Angle Nat → Nat

structure Columns where
  a : Column
  b : Column
  c : Column
deriving Inhabited

-- Both colours are evaluated on the old symbols.
@[inline] def columns (old : Palette) (r : Rule) (v : Star Nat) : Columns :=
  let a := old.side v.a
  let b := old.side v.b
  let c := old.side v.c
  ⟨(r ⟨v.shape.u,v.a,c⟩,r ⟨v.shape.v,a,v.b⟩),
   (r ⟨v.shape.v,v.b,a⟩,r ⟨v.shape.w,b,v.c⟩),
   (r ⟨v.shape.w,v.c,b⟩,r ⟨v.shape.u,c,v.a⟩)⟩

-- The premise of the induction step allows any enumeration of the
-- possible columns, provided every local column was included.
structure Layer where
  rule : Rule
  pairs : Array (Array Column)
  index : Nat → Column → Column → Nat
  palette : Palette

@[inline] def Layer.allowed (l : Layer) (i : Nat) := l.pairs.getD i #[]

def Layer.accepts (l : Layer) (p : Palette) (i : Nat) (c : Column) : Bool :=
  (l.allowed i).contains c && (l.allowed (p.side i)).contains c.swap

def Layer.testStar (l : Layer) (p : Palette) (v : Star Nat) : Bool :=
  let t := columns p l.rule v
  l.accepts p v.a t.a && l.accepts p v.b t.b && l.accepts p v.c t.c

def Layer.testView (l : Layer) (p : Palette) (i : Nat) : Bool :=
  (l.allowed i).all fun a => (l.allowed (p.rev i)).all fun b =>
    let n := l.index i a b
    n < l.palette.size && l.palette.raw n == p.raw i &&
    l.palette.rev n == l.index (p.rev i) b a &&
    l.palette.side n == l.index (p.side i) a.swap b.swap

def Layer.check (l : Layer) (u : Stage) : Bool :=
  u.stars.all (l.testStar u.pal) &&
    (Array.range u.pal.size).all (l.testView u.pal)

@[inline] def Layer.extend (l : Layer) (p : Palette) (v : Star Nat) : Array (Star Nat) :=
  let t := columns p l.rule v
  (l.allowed (p.rev v.a)).flatMap fun i =>
  (l.allowed (p.rev v.b)).flatMap fun j =>
  (l.allowed (p.rev v.c)).map fun k =>
    ⟨v.shape, l.index v.a t.a i, l.index v.b t.b j, l.index v.c t.c k⟩

def Layer.next (l : Layer) (u : Stage) : Stage :=
  ⟨l.palette, u.stars.flatMap (l.extend u.pal)⟩

namespace Layer
variable {X : Type} {D : Diagram X} {f : X → Nat} {u : Stage} {l : Layer}

def atView (D : Diagram X) (f : X → Nat) (l : Layer) (i : X) :=
  l.rule ⟨(D.mate i).1, f i, f (D.mate i).2⟩

def near (D : Diagram X) (f : X → Nat) (l : Layer) (i : X) : Column :=
  (atView D f l i, atView D f l (D.side i))

def paint (D : Diagram X) (f : X → Nat) (l : Layer) (i : X) : Nat :=
  l.index (f i) (near D f l i) (near D f l (D.rev i))

theorem near_side (h : Legal D) (f : X → Nat) (l : Layer) (i : X) :
    near D f l (D.side i) = (near D f l i).swap := by
  simp [near, h.side_twice]

theorem near_star (l : Layer) (r : Represents D u f) {v : Star X} (h : Fits D v) :
    columns u.pal l.rule (v.map f) =
      ⟨near D f l v.a, near D f l v.b, near D f l v.c⟩ := by
  simp only [columns, near, atView, Star.map, r.side, h.atA, h.atB, h.atC, h.otherA,
    h.otherB, h.otherC]

theorem near_allowed (h : Legal D) (r : Represents D u f) (ok : l.check u = true) (i : X) :
    near D f l i ∈ l.allowed (f i) := by
  obtain ⟨v,hv,hi⟩ := h.cover i
  unfold check at ok
  rw [Bool.and_eq_true] at ok
  have k := onArray ok.1 (r.covers v hv)
  simp only [testStar, near_star l r (h.stars v hv)] at k
  simp only [accepts, Star.map, r.side,
    Bool.and_eq_true, Array.contains_iff_mem] at k
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
  · exact k.1.1.1
  · exact k.1.2.1
  · exact k.2.1
  · rw [near_side h]
    exact k.1.1.2
  · rw [near_side h]
    exact k.1.2.2
  · rw [near_side h]
    exact k.2.2

theorem paint_spec (h : Legal D) (r : Represents D u f) (ok : l.check u = true) (i : X) :
    paint D f l i < l.palette.size ∧
    l.palette.raw (paint D f l i) = D.raw i ∧
    l.palette.rev (paint D f l i) = paint D f l (D.rev i) ∧
    l.palette.side (paint D f l i) = paint D f l (D.side i) := by
  have pre := near_allowed h r ok i
  have post := near_allowed h r ok (D.rev i)
  rw [← r.rev i] at post
  unfold check at ok
  rw [Bool.and_eq_true] at ok
  have v := onArray ok.2 (Array.mem_range.mpr (r.valid i))
  unfold testView at v
  have w := onArray v pre
  have z := onArray w post
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, r.raw, r.rev, r.side] at z
  simp only [paint, h.rev_twice, h.commute, near_side h]
  exact ⟨z.1.1.1,z.1.1.2,z.1.2,z.2⟩

theorem extend_representation (h : Legal D) (r : Represents D u f) (ok : l.check u = true) :
    Represents D (l.next u) (paint D f l) := by
  have v := paint_spec h r ok
  refine ⟨fun i => (v i).1, fun i => (v i).2.1, fun i => (v i).2.2.2,
    fun i => (v i).2.2.1, ?_⟩
  intro t ht
  simp only [next, Array.mem_flatMap]
  refine ⟨_, r.covers t ht, ?_⟩
  simp only [extend, near_star l r (h.stars t ht)]
  simp only [Array.mem_flatMap, Array.mem_map,
    Star.map, r.rev]
  exact ⟨_, near_allowed h r ok (D.rev t.a), _, near_allowed h r ok (D.rev t.b),
    _, near_allowed h r ok (D.rev t.c), rfl⟩

end Layer
end Negami

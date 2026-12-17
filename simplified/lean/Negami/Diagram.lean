import Negami.Frame

namespace Negami
set_option autoImplicit false

structure Shape where
  a : Port
  b : Port
  c : Port
  u : Turn
  v : Turn
  w : Turn
deriving Repr, DecidableEq, Inhabited

def shapes : Array Shape := #[
  ⟨.y, .y, .y, .skip, .skip, .skip⟩,
  ⟨.y, .y, .y, .dotted, .dotted, .dotted⟩,
  ⟨.y, .e, .p, .skip, .skip, .skip⟩,
  ⟨.l, .m, .m, .skip, .skip, .plain⟩,
  ⟨.d, .m, .m, .skip, .skip, .dotted⟩]

structure Star (X : Type) where
  shape : Shape
  a : X
  b : X
  c : X
deriving Repr, DecidableEq, Inhabited

structure Angle (X : Type) where
  turn : Turn
  a : X
  b : X
deriving Repr, DecidableEq, Inhabited, Ord, Hashable

variable {X Y : Type}

def Angle.map (f : X → Y) (a : Angle X) : Angle Y :=
  ⟨a.turn, f a.a, f a.b⟩

def Angle.swap (a : Angle X) : Angle X := ⟨a.turn, a.b, a.a⟩

def Angle.orient (a : Angle X) (flip : Bool) : Angle X :=
  if flip then a.swap else a

def Star.map (f : X → Y) (v : Star X) : Star Y :=
  ⟨v.shape, f v.a, f v.b, f v.c⟩

def Star.corners (side : X → X) (v : Star X) : List (Angle X) :=
  [⟨v.shape.u, side v.c, v.a⟩, ⟨v.shape.v, side v.a, v.b⟩,
   ⟨v.shape.w, side v.b, v.c⟩]

-- X indexes actual link views. The function mate gives the turn and
-- the other view at the same corner.
structure Diagram (X : Type) where
  raw : X → Link
  side : X → X
  rev : X → X
  mate : X → Turn × X
  vertices : List (Star X)
  faces : List (List (Angle X))

variable (D : Diagram X)

structure Fits (v : Star X) : Prop where
  allowed : v.shape ∈ shapes
  typeA : (D.raw v.a).src = v.shape.a
  typeB : (D.raw v.b).src = v.shape.b
  typeC : (D.raw v.c).src = v.shape.c
  atA : D.mate v.a = (v.shape.u, D.side v.c)
  atB : D.mate v.b = (v.shape.v, D.side v.a)
  atC : D.mate v.c = (v.shape.w, D.side v.b)
  otherA : D.mate (D.side v.a) = (v.shape.v, v.b)
  otherB : D.mate (D.side v.b) = (v.shape.w, v.c)
  otherC : D.mate (D.side v.c) = (v.shape.u, v.a)

-- A route is a directed walk through a list of corners. Its state on
-- entry to a link is the link view in the direction of travel and the
-- current frame. Orientations of individual corners are arbitrary.
inductive Route (floor : X → Prop) :
    X → Frame → List (Angle X) → X → Frame → Bag → Prop where
| empty (u : X) (f : Frame) : Route floor u f [] u f zero
| step {u v z : X} {f q : Frame} {b : Bag} {a : Angle X} {l : List (Angle X)}
    (dir : Bool)
    (hu : u = D.rev (a.orient dir).a)
    (hv : v = (a.orient dir).b)
    (left : floor u) (right : floor v)
    (tail : Route floor v (readStep (D.raw u) a.turn f).frame l z q b) :
    Route floor u f (a::l) z q ((readStep (D.raw u) a.turn f).tally +. b)

-- The least view on the face can be used as the starting view for
-- any ranking. Both frame and link must return, and the record must
-- pass the face tests of Section 4.
def Facial (l : List (Angle X)) : Prop :=
  l ≠ [] ∧ ∀ rank : X → Nat,
    ∃ (left right : List (Angle X)) (s : X) (r : Bag),
      l = left ++ right ∧ r.qualifies = true ∧
      Route D (fun v => rank s ≤ rank v) s first (right ++ left) s first r

structure Skeleton : Prop where
  valid : ∀ i, D.raw i ∈ rawLinks
  side_twice : ∀ i, D.side (D.side i) = i
  rev_twice : ∀ i, D.rev (D.rev i) = i
  commute : ∀ i, D.rev (D.side i) = D.side (D.rev i)
  opposite : ∀ i, D.raw (D.side i) = (D.raw i).other
  reverse : ∀ i, D.raw (D.rev i) = (D.raw i).reverse
  stars : ∀ v ∈ D.vertices, Fits D v
  cover : ∀ i, ∃ v ∈ D.vertices,
    i ∈ [v.a,v.b,v.c,D.side v.a,D.side v.b,D.side v.c]
  incidence : (D.vertices.flatMap (Star.corners D.side)).Perm D.faces.flatten
  euler : D.vertices.length < 2 * D.faces.length

structure Legal : Prop extends Skeleton D where
  faces : ∀ l ∈ D.faces, Facial D l

end Negami

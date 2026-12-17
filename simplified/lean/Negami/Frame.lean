import Std

namespace Negami
set_option autoImplicit false

-- Number the parts in pairs as in Section 2.
structure Frame where
  a : Nat
  b : Nat
  c : Nat
deriving Repr, DecidableEq, Inhabited

def first : Frame := ⟨0, 2, 4⟩

def frames : List Frame :=
  (List.range 6).flatMap fun a => (List.range 6).flatMap fun b =>
    (List.range 6).filterMap fun c =>
      if a / 2 ≠ b / 2 ∧ b / 2 ≠ c / 2 ∧ a / 2 ≠ c / 2 then some ⟨a,b,c⟩ else none

def opposite (a : Nat) := a ^^^ 1
def Frame.straight (s : Frame) : Frame := ⟨s.b, s.c, s.a⟩
def Frame.bend (s : Frame) : Frame := ⟨s.b, opposite s.a, opposite s.c⟩
def Frame.switched (s : Frame) : Frame := ⟨s.a, s.b, opposite s.c⟩

def Frame.triple (s : Frame) : Nat :=
  let part (i : Nat) := (i % 2) <<< (i / 2)
  part s.a + part s.b + part s.c

structure Bag where
  a : Nat := 0
  b : Nat := 0
  c : Nat := 0
  d : Nat := 0
  e : Nat := 0
  f : Nat := 0
  repeatable : Nat := 0
  corners : Fin 5 := 0
deriving Repr, DecidableEq, Inhabited

def zero : Bag := {}

@[inline] def Bag.add (p q : Bag) : Bag :=
  ⟨p.a + q.a, p.b + q.b, p.c + q.c, p.d + q.d, p.e + q.e, p.f + q.f,
    p.repeatable ||| q.repeatable, ⟨min 4 (p.corners.val + q.corners.val), by omega⟩⟩

infixl:65 " +. " => Bag.add

theorem Bag.assoc (u v w : Bag) : (u +. v) +. w = u +. (v +. w) := by
  simp [Bag.add, Nat.add_assoc, Nat.or_assoc, Fin.ext_iff]
  all_goals omega

@[simp] theorem Bag.add_zero (u : Bag) : u +. zero = u := by
  cases u
  simp [Bag.add, zero, Fin.ext_iff]
  all_goals omega

@[simp] theorem Bag.zero_add (u : Bag) : zero +. u = u := by
  cases u
  simp [Bag.add, zero, Fin.ext_iff]
  all_goals omega

def Bag.count (b : Bag) (i : Nat) : Nat :=
  match i with
  | 0 => b.a
  | 1 => b.b
  | 2 => b.c
  | 3 => b.d
  | 4 => b.e
  | _ => b.f

def separates (m i j : Nat) : Bool :=
  (List.range 8).any fun t =>
    m.testBit t && (t.testBit (i/2) == (i%2 == 1)) && (t.testBit (j/2) != (j%2 == 1))

@[inline] def Bag.qualifies (b : Bag) : Bool :=
  let s := b.a + b.b
  if s != b.c + b.d || s != b.e + b.f then false
  else if s == 0 then b.corners == 4
  else (List.range 6).all fun i =>
    (List.range 6).all fun j =>
      b.count i >= b.count j || separates b.repeatable i j

inductive Port
| d | e | l | m | p | q | y
deriving Repr, Ord, DecidableEq, Inhabited, Hashable

inductive Turn
| skip | plain | dotted
deriving Repr, Ord, DecidableEq, Inhabited, Hashable

-- On an M edge endpoint marks are coded 0 (m), 1 (unmarked e), 2 (marked e).
structure Link where
  src : Port
  dst : Port
  code : Nat
  x : Nat := 0
  y : Nat := 0
deriving Repr, Ord, DecidableEq, Inhabited, Hashable

def Link.reverse (e : Link) : Link := ⟨e.dst,e.src,e.code,e.y,e.x⟩
def Link.path (e : Link) : Bool := e.src == .p || e.src == .q
def Link.ordinary (e : Link) : Bool := e.src == .m || e.src == .e

def Link.other (e : Link) : Link :=
  let change (x : Port) := if x == .p then Port.q else Port.p
  let mark (x : Nat) := if x == 0 then 0 else 3-x
  if e.path then {src := change e.src, dst := change e.dst, code := e.code}
  else if e.ordinary then {e with x := mark e.x, y := mark e.y}
  else if e.src == .d || e.dst == .d then e
  else {e with code := e.code ^^^ 1}

def rawLinks : List Link :=
  let s : List Link :=
    [Port.y, .l, .d].flatMap fun a => [Port.y, .l, .d].flatMap fun b =>
    [0,1].flatMap fun h => [0,1].filterMap fun m =>
      if (a ≠ .d ∨ b ≠ .d) ∧ (m = 0 ∨ (a ≠ .d ∧ b ≠ .d)) then
        some {src := a, dst := b, code := 2*h+m}
      else none
  let port (i : Nat) := if i = 0 then Port.m else Port.e
  let m : List Link :=
    [0,1,2].flatMap fun x => [0,1,2].flatMap fun y => [0,1].map fun b =>
      ⟨port x, port y, b, x, y⟩
  let p : List Link :=
    [Port.p, Port.q].flatMap fun a => [Port.p, Port.q].flatMap fun b =>
    (List.range 4).map fun r => {src := a, dst := b, code := r}
  (s ++ m ++ p).mergeSort fun x y => compare x y != .gt

structure Reading where
  frame : Frame
  tally : Bag
deriving Repr, DecidableEq, Inhabited

def letter (i : Nat) : Bag :=
  match i with
  | 0 => {a := 1}
  | 1 => {b := 1}
  | 2 => {c := 1}
  | 3 => {d := 1}
  | 4 => {e := 1}
  | _ => {f := 1}

def Reading.corner (u : Reading) (bent mark : Bool) : Reading :=
  let f := if bent then u.frame.bend else u.frame.straight
  let w := if mark then letter u.frame.b else zero
  ⟨f, u.tally +. {w with corners := 1}⟩

def Reading.markEnd (u : Reading) (x : Nat) : Reading :=
  if x = 0 then u else u.corner false (x = 2)

def Reading.dots : Nat → Reading → Reading
| 0, u => u
| n+1, u => Reading.dots n (u.corner false true)

def Link.read (e : Link) (s : Frame) : Reading :=
  let start : Reading := ⟨s,zero⟩
  if e.path then
    let r := e.code + if e.src = .q ∧ e.dst = .q then 1 else 0
    let base := if e.code = 0 then start else
      {start with tally := {repeatable := 1 <<< s.triple}}
    Reading.dots r base
  else if e.ordinary then
    let u := start.markEnd e.x
    let v := if e.code = 0 then u else {u with frame := u.frame.switched}
    v.markEnd e.y
  else start.corner (e.code ≥ 2) (e.code % 2 = 1)

def readStep (e : Link) (t : Turn) (s : Frame) : Reading :=
  let u := e.read s
  match t with
  | .skip => u
  | .plain => u.corner false false
  | .dotted => u.corner false true

end Negami

import Negami.Rates

namespace Negami
set_option autoImplicit false

structure Action where
  forward : Array Act
  reverse : Array Act
deriving Inhabited

def makeAction (l : Link) (t : Turn) : Action := Id.run do
  let mut forward := #[]
  let mut back := Array.replicate 48 (default : Act)
  for f in frames do
    let y := readStep l t f
    let j := number y.frame
    back := back.setIfInBounds j (Act.mk forward.size y.tally)
    forward := forward.push (Act.mk j y.tally)
  return ⟨forward,back⟩

def actions : Std.HashMap (Link × Turn) Action := Id.run do
  let mut out := {}
  for e in rawLinks do
    for t in [Turn.skip,Turn.plain,Turn.dotted] do
      out := out.insert (e,t) (makeAction e t)
  return out

@[inline] def put (fwd back : Digraph) (p : Palette) (a : Angle Nat) (price : Nat) :
    Digraph × Digraph :=
  let i := p.rev a.a
  let m := actions.getD (p.raw i,a.turn) default
  (fwd.modify i (fun l => Edge.mk a.b price m.forward :: l),
   back.modify a.b (fun l => Edge.mk i price m.reverse :: l))

-- The ranking and the order of the edge lists only affect speed.
def makeNetwork (p : Palette) (r : Rates) (q : Nat) : Network := Id.run do
  let mut fwd := Array.replicate p.size ([] : List Edge)
  let mut back := Array.replicate p.size ([] : List Edge)
  for i in [:r.keys.size] do
    let a := r.keys.getD i default
    let cost := r.amounts.getD i 0
    let (x,y) := put fwd back p a cost
    fwd := x
    back := y
    if a.a != a.b then
      let (x,y) := put fwd back p a.swap cost
      fwd := x
      back := y
  let ids := Array.range p.size
  let deg := ids.map fun i => (fwd.getD i []).length + (back.getD i []).length
  let order := ids.qsort (fun i j =>
    let a := deg.getD i 0
    let b := deg.getD j 0
    a > b || (a == b && i < j))
  let mut rank := Array.replicate p.size 0
  for i in [:order.size] do
    rank := rank.setIfInBounds (order.getD i 0) i
  let arrange (es : List Edge) := es.mergeSort fun a b => a.fee ≤ b.fee
  return ⟨q,rank,fwd.map arrange,back.map arrange⟩

def starCheck (p : Palette) (r : Rates) (q : Nat) (v : Star Nat) : Bool :=
  let costs := (v.corners p.side).map r.lookup
  costs.all (fun x => x > 0) && 2*costs.sum ≤ q

def checkPrices (u : Stage) (r : Rates) (g : Network) : Bool :=
  0 < g.quota && g.priority.size == u.pal.size && r.complete g u.pal &&
    u.stars.all (starCheck u.pal r g.quota)

end Negami

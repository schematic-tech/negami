import Negami.Walk

namespace Negami
set_option autoImplicit false

def improve (x : Offer) : List Offer → List Offer
  | [] => [x]
  | y::ys => if x.log = y.log then x::ys else y::improve x ys

/-- The proposal algorithm for one half of the walk search. Its output
is checked for both initial membership and closure in Negami.Walk. -/
def explore (g : Network) (s : Nat) (backwards : Bool) : Table := Id.run do
  let graph := g.edges backwards
  let start := root s
  let firstOffer : Offer := ⟨zero, 0⟩
  let n := 48 * g.priority.size
  let mut cells := (Array.replicate n ([] : List Offer)).setIfInBounds start.index [firstOffer]
  let mut keys := #[start]
  let mut level := #[(start, firstOffer)]
  let lim := g.quota / 2
  let r := g.rank s
  for _ in [:9] do
    let mut upcoming := #[]
    for (u,x) in level do
      for e in getEdges graph u do
        let fee := x.fee + e.fee
        if fee ≥ lim then break
        if g.rank e.dest < r then continue
        let v := e.endAt u
        let log := combine backwards x.log (e.action u).record
        let ls := cells.getD v.index []
        if ls.any (fun y => y.fee ≤ fee && y.log == log) then continue
        if ls.isEmpty then keys := keys.push v
        let cand : Offer := ⟨log,fee⟩
        cells := cells.setIfInBounds v.index (improve cand ls)
        upcoming := upcoming.push (v,cand)
    level := upcoming
    if level.isEmpty then break
  let mut index := Array.replicate n 0
  let mut result := #[]
  for u in keys do
    index := index.setIfInBounds u.index result.size
    result := result.push (Bucket.mk u (cells.getD u.index []))
  return ⟨result,index⟩

def propose (g : Network) (s : Nat) : Tables :=
  ⟨explore g s false, explore g s true⟩

def rootOk (g : Network) (s : Nat) : Bool := (propose g s).ok g s

def checkNet (g : Network) : Bool :=
  g.quota % 2 == 0 && (List.range g.priority.size).all (rootOk g)

theorem net_bound {g : Network} {s fee : Nat} {r : Bag}
    (ok : checkNet g = true) (member : s < g.priority.size)
    (walk : Walk g s (root s) (root s) fee r)
    (positive : 0 < fee) (passes : r.qualifies = true) :
    g.quota ≤ fee := by
  simp only [checkNet, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at ok
  exact price_bound _ ok.1 (ok.2 s member) walk positive passes

end Negami

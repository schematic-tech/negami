import Negami.Refine

namespace Negami
set_option autoImplicit false

def insertColumn (a : Array Column) (v : Column) :=
  if a.contains v then a else a.push v

@[inline] def insertBoth (ps : Array (Array Column)) (p : Palette) (i : Nat) (x : Column) :=
  let first := ps.modify i (fun a => insertColumn a x)
  first.modify (p.side i) (fun a => insertColumn a x.swap)

def collectPairs (u : Stage) (r : Rule) : Array (Array Column) :=
  let all := u.stars.foldl (fun ps v =>
    let near := columns u.pal r v
    let ps := insertBoth ps u.pal v.a near.a
    let ps := insertBoth ps u.pal v.b near.b
    insertBoth ps u.pal v.c near.c) (Array.replicate u.pal.size #[])
  all.map fun row => row.qsort fun a b => a.1 < b.1 || a.1 == b.1 && a.2 < b.2

structure Extension where
  parent : Nat
  here : Column
  there : Column
deriving Hashable, DecidableEq

-- The hash table serves only to propose indices. The layer test checks
-- how the indices behave on replacing a view by any of the other three.
def refine (u : Stage) (r : Rule) : Layer :=
  let ps := collectPairs u r
  let syms : Array Extension := (Array.range u.pal.size).flatMap fun i =>
    (ps.getD i #[]).flatMap fun here =>
    (ps.getD (u.pal.rev i) #[]).map fun there => ⟨i,here,there⟩
  let tab : Std.HashMap Extension Nat := Std.HashMap.ofList syms.zipIdx.toList
  let num (i : Nat) (a b : Column) := tab.getD ⟨i,a,b⟩ syms.size
  let array := syms.map fun e =>
    Symbol.mk (u.pal.raw e.parent)
      (num (u.pal.side e.parent) e.here.swap e.there.swap)
      (num (u.pal.rev e.parent) e.there e.here)
  ⟨r, ps, num, ⟨array⟩⟩

def iterate (u : Stage) : List Rule → Option Stage
| [] => some u
| r::rs =>
  let l := refine u r
  if l.check u then iterate (l.next u) rs else none

theorem iterate_ok {X : Type} {D : Diagram X} {u v : Stage} {f : X → Nat}
    (h : Legal D) (r : Represents D u f) {rs : List Rule} (ok : iterate u rs = some v) :
    ∃ t, Represents D v t := by
  induction rs generalizing u f with
  | nil =>
    simp only [iterate, Option.some.injEq] at ok
    exact ⟨f, ok ▸ r⟩
  | cons c cs ih =>
    simp only [iterate] at ok
    split at ok
    · rename_i k
      exact ih (Layer.extend_representation h r k) ok
    · contradiction

def colour (t : Nat) : Turn :=
  if t = 0 then .skip else if t = 1 then .plain else .dotted

structure Input where
  rules : List Rule
  quota : Nat
  prices : Array Nat

def decode (source : String) : Option Input := do
  let words := (source.splitToList Char.isWhitespace).filter (!·.isEmpty)
  let some numbers := words.mapM String.toNat? | none
  let a := numbers.toArray
  let n ← a[0]?
  let mut cursor := 1
  let mut rs : Array Rule := #[]
  for _ in [:n] do
    let total ← a[cursor]?
    cursor := cursor+1
    let mut data : Std.HashMap (Angle Nat) Nat := {}
    for _ in [:total] do
      let t ← a[cursor]?
      let x ← a[cursor+1]?
      let y ← a[cursor+2]?
      let z ← a[cursor+3]?
      guard (t < 3 ∧ z > 0)
      let key : Angle Nat := ⟨colour t,x,y⟩
      guard (!data.contains key)
      data := data.insert key z
      cursor := cursor+4
    rs := rs.push fun x => data.getD x 0
  let quota ← a[cursor]?
  return ⟨rs.toList,quota,a.extract (cursor+1) a.size⟩

def Angle.key (a : Angle Nat) : Angle Nat :=
  if a.a ≤ a.b then a else a.swap

theorem Angle.key_swap (a : Angle Nat) : a.swap.key = a.key := by
  cases a with
  | mk t x y =>
    simp only [key, swap]
    by_cases h : x ≤ y <;> by_cases g : y ≤ x <;> simp [h,g] <;> omega

def distinct (u : Stage) : Array (Angle Nat) :=
  let keys : Std.HashSet (Angle Nat) := u.stars.foldl (fun ks v =>
    (v.corners u.pal.side).foldl (fun s a => s.insert a.key) ks) {}
  keys.toArray.qsort fun a b => compare a b == .lt

end Negami

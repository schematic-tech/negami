import Negami.Frame

namespace Negami
set_option autoImplicit false

theorem onArray {α : Type} {as : Array α} {test : α → Bool} {x : α}
    (ok : as.all test = true) (mem : x ∈ as) : test x = true := by
  obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp mem
  exact Array.all_eq_true.mp ok i hi

structure State where
  sym : Nat
  frame : Nat
deriving Repr, DecidableEq, Inhabited

def root (s : Nat) : State := ⟨s,0⟩
@[inline] def State.index (u : State) : Nat := 48*u.sym + u.frame

structure Act where
  target : Nat
  record : Bag
deriving Repr, DecidableEq, Inhabited

structure Edge where
  dest : Nat
  fee : Nat
  motion : Array Act
deriving Inhabited

abbrev Digraph := Array (List Edge)

@[inline] def getEdges (graph : Digraph) (u : State) :=
  graph.getD u.sym []
@[inline] def Edge.action (e : Edge) (u : State) : Act :=
  e.motion.getD u.frame default
@[inline] def Edge.endAt (e : Edge) (u : State) : State :=
  ⟨e.dest, (e.action u).target⟩

structure Network where
  quota : Nat
  priority : Array Nat
  go : Digraph
  back : Digraph
deriving Inhabited

@[inline] def Network.rank (g : Network) (s : Nat) : Nat := g.priority.getD s 0

def Realizes (g : Digraph) (u v : State) (price : Nat) (log : Bag) : Prop :=
  ∃ e ∈ getEdges g u, e.endAt u = v ∧ e.fee = price ∧ (e.action u).record = log

structure Move (g : Network) (s : Nat) (u v : State) (price : Nat) (log : Bag) : Prop where
  before : g.rank s ≤ g.rank u.sym
  after : g.rank s ≤ g.rank v.sym
  forward : Realizes g.go u v price log
  reverse : Realizes g.back v u price log

inductive Walk (g : Network) (s : Nat) : State → State → Nat → Bag → Prop where
| empty (u : State) : Walk g s u u 0 zero
| prepend {u v z : State} {p q : Nat} {a b : Bag} :
    Move g s u v p a → Walk g s v z q b → Walk g s u z (p+q) (a +. b)

structure Offer where
  log : Bag
  fee : Nat
deriving Repr, Inhabited

structure Bucket where
  key : State
  rows : List Offer
deriving Inhabited

-- A failed index lookup yields no entries. Every returned entry comes
-- from an actual bucket at the specified state.
structure Table where
  buckets : Array Bucket
  index : Array Nat
deriving Inhabited

@[inline] def Table.lookup (t : Table) (u : State) : List Offer :=
  match t.buckets[t.index.getD u.index 0]? with
  | none => []
  | some b => if b.key = u then b.rows else []

theorem Table.intro {t : Table} {x : Offer} {u : State} (h : x ∈ t.lookup u) :
    ∃ b ∈ t.buckets, b.key = u ∧ x ∈ b.rows := by
  unfold Table.lookup at h
  split at h
  · simp at h
  · rename_i b he
    split at h
    · rename_i hb
      exact ⟨b, Array.mem_iff_getElem?.mpr ⟨_,he⟩, hb, h⟩
    · simp at h

@[inline] def Table.has (t : Table) (u : State) (cost : Nat) (r : Bag) : Bool :=
  (t.lookup u).any fun v => v.fee ≤ cost && v.log == r

theorem Table.has_iff {t : Table} {u : State} {cost : Nat} {r : Bag} :
    t.has u cost r = true ↔ ∃ v ∈ t.lookup u, v.fee ≤ cost ∧ v.log = r := by
  simp [Table.has]

@[inline] def combine (backwards : Bool) (a b : Bag) :=
  if backwards then b +. a else a +. b

def Network.edges (g : Network) (backwards : Bool) :=
  if backwards then g.back else g.go

-- An independently checked inductive invariant. No correctness result for
-- the work queue which proposes the buckets is required.
def Table.closed (t : Table) (g : Network) (s : Nat) (backwards : Bool) : Bool :=
  t.has (root s) 0 zero &&
  t.buckets.all fun b =>
    b.rows.all fun v =>
      (getEdges (g.edges backwards) b.key).all fun e =>
        if v.fee + e.fee < g.quota / 2 ∧ g.rank s ≤ g.rank e.dest then
          t.has (e.endAt b.key) (v.fee + e.fee) (combine backwards v.log (e.action b.key).record)
        else true

theorem Table.start {t : Table} {g : Network} {s : Nat} {backwards : Bool}
    (ok : t.closed g s backwards = true) : t.has (root s) 0 zero = true :=
  (Bool.and_eq_true _ _ ▸ ok : _ ∧ _).1

theorem Table.extend {t : Table} {g : Network} {s : Nat} {backwards : Bool}
    {u v : State} {p q : Nat} {a b : Bag}
    (ok : t.closed g s backwards = true) (prev : t.has u p a = true)
    (edge : Realizes (g.edges backwards) u v q b)
    (rank : g.rank s ≤ g.rank v.sym) (bound : p + q < g.quota / 2) :
    t.has v (p+q) (combine backwards a b) = true := by
  obtain ⟨e,he,rfl,rfl,rfl⟩ := edge
  obtain ⟨x,hx,hp,rfl⟩ := Table.has_iff.mp prev
  obtain ⟨d,hd,rfl,hx'⟩ := Table.intro hx
  unfold Table.closed at ok
  rw [Bool.and_eq_true] at ok
  have h0 := onArray ok.2 hd
  simp only [List.all_eq_true] at h0
  have h := h0 x hx' e he
  have cut : x.fee + e.fee < g.quota / 2 ∧ g.rank s ≤ g.rank e.dest :=
    ⟨by omega, rank⟩
  simp only [cut] at h
  obtain ⟨v,hv,a,b⟩ := Table.has_iff.mp h
  exact Table.has_iff.mpr ⟨v,hv,by omega,b⟩

def disjoint (g : Network) (l r : Table) : Bool :=
  l.buckets.all fun b =>
    (getEdges g.go b.key).all fun e =>
      let tail := r.lookup (e.endAt b.key)
      b.rows.all fun x =>
        tail.all fun y =>
          if x.fee + e.fee + y.fee < g.quota then
            !(x.log +. (e.action b.key).record +. y.log).qualifies
          else true

theorem join {g : Network} {l r : Table} {u v : State} {p q m : Nat} {a b c : Bag}
    (ok : disjoint g l r = true)
    (pre : l.has u p a = true) (post : r.has v q c = true)
    (e : Realizes g.go u v m b) (under : p+m+q < g.quota) :
    (a +. b +. c).qualifies = false := by
  obtain ⟨e, he, rfl,rfl,rfl⟩ := e
  obtain ⟨x,hx,hp,rfl⟩ := Table.has_iff.mp pre
  obtain ⟨y,hy,hq,rfl⟩ := Table.has_iff.mp post
  obtain ⟨d,hd,rfl,hx'⟩ := Table.intro hx
  unfold disjoint at ok
  have h0 := onArray ok hd
  simp only [List.all_eq_true] at h0
  have h := h0 e he x hx' y hy
  have hlt : x.fee + e.fee + y.fee < g.quota := by omega
  simpa [hlt] using h

theorem backwardTable {g : Network} {s : Nat} {right : Table}
    (ok : right.closed g s true = true) {u z : State} {fee : Nat} {r : Bag}
    (walk : Walk g s u z fee r) (hz : z = root s) (short : fee < g.quota / 2) :
    right.has u fee r = true := by
  induction walk with
  | empty => exact hz.symm ▸ Table.start ok
  | @prepend u v z p q a b first tail ih =>
    have prev := ih hz (by omega)
    have h := Table.extend ok prev first.reverse first.before (by omega)
    simpa only [combine, ite_true, Nat.add_comm q p] using h

-- Cross a step as soon as the remaining suffix costs less than half.
-- Until that happens the prefix also costs strictly less than half.
theorem walkBound {g : Network} {s : Nat} {l r : Table}
    (even : g.quota % 2 = 0)
    (left : l.closed g s false = true) (right : r.closed g s true = true)
    (apart : disjoint g l r = true)
    {u z : State} {p : Nat} {a : Bag}
    (walk : Walk g s u z p a) (hz : z = root s)
    {k : Nat} {b : Bag} (start : l.has u k b = true)
    (positive : 0 < p) (under : k+p < g.quota) :
    (b +. a).qualifies = false := by
  induction walk generalizing k b with
  | empty => omega
  | @prepend u v z h p x a first tail ih =>
    by_cases hp : p < g.quota / 2
    · have suffix := backwardTable right tail hz hp
      rw [← Bag.assoc]
      exact join apart start suffix first.forward (by omega)
    · have next := Table.extend left start first.forward first.after (by omega)
      rw [← Bag.assoc]
      exact ih hz next (by omega) (by omega)

structure Tables where
  left : Table
  right : Table
deriving Inhabited

def Tables.ok (t : Tables) (g : Network) (s : Nat) : Bool :=
  t.left.closed g s false && t.right.closed g s true && disjoint g t.left t.right

theorem price_bound {g : Network} {s : Nat} (t : Tables)
    (even : g.quota % 2 = 0) (ok : t.ok g s = true)
    {fee : Nat} {r : Bag} (walk : Walk g s (root s) (root s) fee r)
    (positive : 0 < fee) (passes : r.qualifies = true) :
    g.quota ≤ fee := by
  unfold Tables.ok at ok
  simp only [Bool.and_eq_true] at ok
  by_cases h : g.quota ≤ fee
  · exact h
  have cut := walkBound even ok.1.1 ok.1.2 ok.2 walk rfl (Table.start ok.1.1) positive (by omega)
  simp [passes] at cut

end Negami

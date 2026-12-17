import Negami.Colours
import Negami.Builder

namespace Negami
set_option autoImplicit false

-- The cost used at a corner is symmetric. The index can be arbitrary.
-- It is used only after verifying that it returns the requested key.
structure Rates where
  keys : Array (Angle Nat)
  amounts : Array Nat
  index : Std.HashMap (Angle Nat) Nat

def makeRates (u : Stage) (prices : Array Nat) : Rates :=
  let ks := distinct u
  ⟨ks, prices, Std.HashMap.ofList ks.zipIdx.toList⟩

@[inline] def Rates.lookup (r : Rates) (a : Angle Nat) : Nat :=
  let i := r.index.getD a.key r.keys.size
  if r.keys[i]? = some a.key then r.amounts.getD i 0 else 0

def number (f : Frame) : Nat := frames.idxOf f
theorem first_number : number first = 0 := by decide
theorem first_in : first ∈ frames := by decide

-- The search graph must support the very same transition in both
-- directions, with a record read in the forward orientation.
def agrees (a b : Edge) (e : Link) (t : Turn) (f : Frame) : Bool :=
  let y := readStep e t f
  let j := number y.frame
  j < frames.length &&
    a.motion.getD (number f) default == Act.mk j y.tally &&
    b.motion.getD j default == Act.mk (number f) y.tally

def supports (g : Network) (p : Palette) (a : Angle Nat) (price : Nat) : Bool :=
  let src := p.rev a.a
  (g.go.getD src []).any fun u =>
    u.dest == a.b && u.fee == price &&
    (g.back.getD a.b []).any fun v =>
      v.dest == src && v.fee == price && frames.all (agrees u v (p.raw src) a.turn)

def listed (g : Network) (p : Palette) (a : Angle Nat) (price : Nat) : Bool :=
  price > 0 && 20*price ≥ g.quota &&
  supports g p a price && supports g p a.swap price

def Rates.complete (r : Rates) (g : Network) (p : Palette) : Bool :=
  r.keys.size == r.amounts.size &&
    (Array.range r.keys.size).all fun i =>
      listed g p (r.keys.getD i default) (r.amounts.getD i 0)

theorem agrees_ok {a b : Edge} {e : Link} {t : Turn} {f : Frame}
    (ok : agrees a b e t f = true) :
    let y := readStep e t f
    y.frame ∈ frames ∧
    a.motion.getD (number f) default = Act.mk (number y.frame) y.tally ∧
    b.motion.getD (number y.frame) default = Act.mk (number f) y.tally := by
  simp only [agrees, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, number,
    List.idxOf_lt_length_iff] at ok
  exact ⟨ok.1.1,ok.1.2,ok.2⟩

theorem supports_ok {g : Network} {p : Palette} {a : Angle Nat} {price : Nat}
    (ok : supports g p a price = true) {f : Frame} (hf : f ∈ frames) {s : Nat}
    (low : g.rank s ≤ g.rank (p.rev a.a)) (high : g.rank s ≤ g.rank a.b) :
    let src := p.rev a.a
    let y := readStep (p.raw src) a.turn f
    y.frame ∈ frames ∧
    Move g s ⟨src,number f⟩ ⟨a.b,number y.frame⟩ price y.tally := by
  simp only [supports, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  obtain ⟨u,hu,⟨ud,uf⟩,v,hv,⟨vd,vf⟩,all⟩ := ok
  obtain ⟨outbound,forward,reverse⟩ := agrees_ok (all f hf)
  refine ⟨outbound, low, high, ?_, ?_⟩
  · exact ⟨u, hu, by simp only [Edge.endAt, Edge.action, forward, ud], uf,
      by simp only [Edge.action, forward]⟩
  · exact ⟨v, hv, by simp only [Edge.endAt, Edge.action, reverse, vd], vf,
      by simp only [Edge.action, reverse]⟩

theorem Rates.lookup_ok {r : Rates} {g : Network} {p : Palette}
    (ok : r.complete g p = true) {a : Angle Nat} (pos : r.lookup a > 0) (dir : Bool) :
    supports g p (a.orient dir) (r.lookup a) = true := by
  simp only [complete, Bool.and_eq_true, beq_iff_eq] at ok
  simp only [lookup] at pos ⊢
  split at pos
  · rename_i h
    obtain ⟨i,ha⟩ := getElem?_eq_some_iff.mp h
    have e := onArray ok.2 (Array.mem_range.mpr i)
    have q : r.keys.getD (r.index.getD a.key r.keys.size) default = a.key := by
      unfold Array.getD
      split
      · exact ha
      · contradiction
    rw [q] at e
    simp only [listed, Bool.and_eq_true] at e
    simp only [h, ↓reduceIte]
    have both := And.intro e.1.2 e.2
    generalize r.amounts.getD (r.index.getD a.key r.keys.size) 0 = amount at both ⊢
    cases dir <;> unfold Angle.orient <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · unfold Angle.key at both
      split at both
      · exact both.1
      · exact both.2
    · unfold Angle.key at both
      split at both
      · exact both.2
      · exact both.1
  · omega

end Negami

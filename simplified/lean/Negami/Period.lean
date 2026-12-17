import Negami.Balance

namespace Negami
set_option autoImplicit false

-- This is the count vector of the triple encoded by three bits.
def tripleBag (t : Nat) : Bag :=
  ⟨if t.testBit 0 then 0 else 1, if t.testBit 0 then 1 else 0,
   if t.testBit 1 then 0 else 1, if t.testBit 1 then 1 else 0,
   if t.testBit 2 then 0 else 1, if t.testBit 2 then 1 else 0, 0, 3⟩

def copies (t : Nat) : Nat → Bag
| 0 => zero
| n+1 => tripleBag t +. copies t n

theorem copies_part (t n j : Nat) (small : j < 3) :
    (copies t n).part j = n := by
  have once : (tripleBag t).part j = 1 := by
    have h : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases h with rfl|rfl|rfl <;> simp [Bag.part, Bag.count, tripleBag] <;>
      split <;> rfl
  induction n with
  | zero =>
    have empty (i : Nat) : zero.count i = 0 := by unfold Bag.count; split <;> rfl
    simp [copies,Bag.part,empty]
  | succ n ih => rw [copies, Bag.part_add, once, ih, Nat.add_comm]

def includesLabel (t j : Nat) : Bool := t.testBit (j/2) == (j%2 == 1)

theorem copies_count (t n i : Nat) (small : i < 6) :
    (copies t n).count i = if includesLabel t i then n else 0 := by
  have once : (tripleBag t).count i = if includesLabel t i then 1 else 0 := by
    have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Bag.count,tripleBag,includesLabel]
    · split <;> split <;> omega
    · cases t.testBit 1 <;> rfl
    · cases t.testBit 2 <;> rfl
  induction n with
  | zero => simp [copies,zero,Bag.count]; split <;> rfl
  | succ n ih => rw [copies, Bag.count_add, once, ih]; split <;> omega

theorem copies_safe {u : Bag} (t n : Nat) (ht : t < 8)
    (seen : u.repeatable.testBit t = true) (dot : 0 < u.total) :
    Growth u (copies t n +. u) := by
  constructor
  · omega
  · rw [Bag.total_add]
    omega
  · intro i oi j oj
    rw [Bag.part_add,Bag.part_add,copies_part t n i oi,copies_part t n j oj]
    omega
  · intro i oi j oj miss
    rw [Bag.count_add,Bag.count_add,copies_count t n i oi,copies_count t n j oj]
    have h : includesLabel t i = true → includesLabel t j = true := by
      intro got
      by_cases also : includesLabel t j = true
      · exact also
      · exfalso
        apply miss
        apply List.any_eq_true.mpr
        refine ⟨t,List.mem_range.mpr ht,?_⟩
        simp only [Bool.and_eq_true]
        refine ⟨⟨seen,got⟩, ?_⟩
        simp [includesLabel] at also
        simpa using also
    split <;> split <;> first | omega | contradiction | solve_by_elim

theorem triple_cycle {f : Frame} (hf : f ∈ frames) :
    Reading.dots 3 ⟨f,zero⟩ = ⟨f,tripleBag f.triple⟩ ∧ f.triple < 8 := by
  have check : frames.all (fun x =>
      Reading.dots 3 ⟨x,zero⟩ == ⟨x,tripleBag x.triple⟩ && x.triple < 8) = true := by
    decide
  simpa using List.all_eq_true.mp check f hf

theorem dots_add (n m : Nat) (u : Reading) :
    Reading.dots (n+m) u = Reading.dots m (Reading.dots n u) := by
  induction n generalizing u with
  | zero => simp [Reading.dots]
  | succ n ih => rw [Nat.succ_add, Reading.dots, Reading.dots, ih]

def Reading.withEarlier (r : Reading) (b : Bag) : Reading := ⟨r.frame,b +. r.tally⟩

theorem dots_earlier (n : Nat) (u : Reading) (b : Bag) :
    Reading.dots n (u.withEarlier b) = (Reading.dots n u).withEarlier b := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    rw [Reading.dots, Reading.dots]
    have h : (u.withEarlier b).corner false true =
        (u.corner false true).withEarlier b := by
      simp [Reading.corner,Reading.withEarlier,Bag.assoc]
    rw [h,ih]

theorem full_triples {f : Frame} (hf : f ∈ frames) (n : Nat) :
    Reading.dots (3*n) ⟨f,zero⟩ = ⟨f,copies f.triple n⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, Nat.add_comm, dots_add, (triple_cycle hf).1]
    have h : (⟨f,tripleBag f.triple⟩ : Reading) =
        (Reading.mk f zero).withEarlier (tripleBag f.triple) := by simp [Reading.withEarlier]
    rw [h,dots_earlier,ih]
    rfl

theorem one_letter (j : Nat) : (letter j).total = 1 ∧ (letter j).repeatable = 0 := by
  unfold letter
  split <;> exact ⟨rfl,rfl⟩

theorem corner_mask (u : Reading) (x : Bool) :
    (u.corner false x).tally.repeatable = u.tally.repeatable := by
  cases x <;> simp [Reading.corner,Bag.add,zero,(one_letter u.frame.b).2]

theorem corner_mark (u : Reading) (x : Bool) :
    (u.corner false x).tally.total = u.tally.total + (if x then 1 else 0) := by
  cases x
  · simp [Reading.corner,Bag.add,zero,Bag.total]
  · simp only [Reading.corner,Bag.total_add,↓reduceIte]
    exact congrArg (u.tally.total + ·) (one_letter u.frame.b).1

theorem dots_info (n : Nat) (u : Reading) :
    (Reading.dots n u).tally.repeatable = u.tally.repeatable ∧
    (Reading.dots n u).tally.total = u.tally.total + n := by
  induction n generalizing u with
  | zero => simp [Reading.dots]
  | succ n ih =>
    rw [Reading.dots]
    have h := ih (u.corner false true)
    rw [corner_mask, corner_mark] at h
    constructor
    · exact h.1
    · simp only [h.2,↓reduceIte]
      omega

theorem path_info {e : Link} (hp : e.path = true) (hr : 0 < e.code) (t : Turn) (f : Frame) :
    (readStep e t f).tally.repeatable.testBit f.triple = true ∧
    0 < (readStep e t f).tally.total := by
  have h₁ : (e.read f).tally.repeatable.testBit f.triple = true := by
    simp [Link.read,hp,Nat.ne_of_gt hr,(dots_info _ _).1,Nat.one_shiftLeft]
  have h₂ : 0 < (e.read f).tally.total := by
    simp only [Link.read,hp,Nat.ne_of_gt hr,↓reduceIte,(dots_info _ _).2]
    omega
  cases t <;> simp only [readStep,corner_mask,corner_mark,h₁, true_and] <;> omega

-- n is the number of omitted groups of three. A positive value is
-- possible only on a shortened path with positive retained length.
def Admissible (e : Link) (n : Nat) : Prop :=
  n = 0 ∨ (e.path = true ∧ e.code > 0)

def readLong (e : Link) (n : Nat) (t : Turn) (f : Frame) : Reading :=
  let a := Reading.dots (3*n) ⟨f,zero⟩
  (readStep e t a.frame).withEarlier a.tally

theorem shorten {e : Link} {n : Nat} {f : Frame} (t : Turn)
    (hf : f ∈ frames) (ok : Admissible e n) :
    (readLong e n t f).frame = (readStep e t f).frame ∧
    Growth (readStep e t f).tally (readLong e n t f).tally := by
  simp only [readLong,full_triples hf,Reading.withEarlier]
  refine ⟨trivial, ?_⟩
  rcases ok with rfl|⟨hp,hr⟩
  · rw [copies,Bag.zero_add]
    exact Growth.refl _
  · have h := path_info hp hr t f
    exact copies_safe _ _ (triple_cycle hf).2 h.1 h.2

end Negami

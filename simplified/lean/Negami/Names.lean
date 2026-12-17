import Negami.Period

namespace Negami
set_option autoImplicit false

def Frame.valid (s : Frame) : Prop :=
  s.a < 6 ∧ s.b < 6 ∧ s.c < 6 ∧
  s.a / 2 ≠ s.b / 2 ∧ s.b / 2 ≠ s.c / 2 ∧ s.a / 2 ≠ s.c / 2

theorem mem_frames_iff {s : Frame} : s ∈ frames ↔ s.valid := by
  simp only [frames,List.mem_flatMap,List.mem_range,List.mem_filterMap]
  constructor
  · rintro ⟨a,ha,b,hb,c,hc,k⟩
    split at k
    · rename_i parts
      cases k
      exact ⟨ha,hb,hc,parts⟩
    · contradiction
  · intro h
    exact ⟨s.a,h.1,s.b,h.2.1,s.c,h.2.2.1,by simp [h.2.2.2]⟩

theorem opposed {i : Nat} (h : i < 6) : opposite i < 6 ∧ opposite i / 2 = i / 2 := by
  have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem straight_mem {f : Frame} (h : f ∈ frames) : f.straight ∈ frames := by
  rw [mem_frames_iff] at *
  simp [Frame.valid, Frame.straight] at *
  omega

theorem bend_mem {f : Frame} (h : f ∈ frames) : f.bend ∈ frames := by
  rw [mem_frames_iff] at *
  have ha := opposed h.1
  have hc := opposed h.2.2.1
  simp [Frame.valid, Frame.bend] at *
  omega

theorem switched_mem {f : Frame} (h : f ∈ frames) : f.switched ∈ frames := by
  rw [mem_frames_iff] at *
  have hc := opposed h.2.2.1
  simp [Frame.valid, Frame.switched] at *
  omega

def rename (p : Nat → Nat) (x : Frame) : Frame := ⟨p x.a,p x.b,p x.c⟩

structure Renaming (p : Nat → Nat) : Prop where
  stays : ∀ i < 6, p i < 6
  opposite_eq : ∀ i < 6, p (opposite i) = opposite (p i)
  injective : ∀ i < 6, ∀ j < 6, p i = p j → i = j
  surjective : ∀ i < 6, ∃ j < 6, p j = i

def normalize (f : Frame) (i : Nat) : Nat :=
  if f.a = i then 0 else if opposite f.a = i then 1 else
  if f.b = i then 2 else if opposite f.b = i then 3 else
  if f.c = i then 4 else 5

def original (f : Frame) (i : Nat) : Nat :=
  let x := if i<2 then f.a else if i<4 then f.b else f.c
  if i%2=0 then x else opposite x

private def named (f : Frame) : Bool :=
  rename (normalize f) f == first &&
  (List.range 6).all fun i =>
    normalize f i < 6 && original f i < 6 &&
    normalize f (opposite i) == opposite (normalize f i) &&
    original f (normalize f i) == i && normalize f (original f i) == i

set_option maxHeartbeats 800000 in
theorem normalization {f : Frame} (hf : f ∈ frames) :
    Renaming (normalize f) ∧ rename (normalize f) f = first := by
  have ok : frames.all named = true := by decide
  have h := List.all_eq_true.mp ok f hf
  simp only [named, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq,beq_iff_eq] at h
  refine ⟨⟨?_,?_,?_,?_⟩,h.1⟩
  · exact fun i hi => (h.2 i hi).1.1.1.1
  · exact fun i hi => (h.2 i hi).1.1.2
  · intro i hi j hj e
    exact ((h.2 i hi).1.2).symm.trans ((congrArg (original f) e).trans (h.2 j hj).1.2)
  · intro i hi
    exact ⟨original f i,(h.2 i hi).1.1.1.2,(h.2 i hi).2⟩

structure Counts (p : Nat → Nat) (a b : Bag) : Prop where
  corners : a.corners = b.corners
  entries : ∀ i < 6, a.count i = b.count (p i)

variable {p : Nat → Nat} {a b c d : Bag}

theorem Counts.add (u : Counts p a b) (v : Counts p c d) : Counts p (a +. c) (b +. d) := by
  constructor
  · simp [Bag.add,u.corners,v.corners]
  · intro i hi
    rw [Bag.count_add,Bag.count_add,u.entries i hi,v.entries i hi]

theorem Counts.base (p : Nat → Nat) (x y : Nat) :
    Counts p {repeatable := x} {repeatable := y} := by
  have h : ∀ m j, Bag.count {repeatable := m} j = 0 := by
    intro m j
    unfold Bag.count
    split <;> rfl
  exact ⟨rfl,fun _ _ => by rw [h,h]⟩

theorem Counts.balanced (m : Renaming p) (u : Counts p a b) (h : Balanced a) : Balanced b := by
  constructor
  · intro i hi j hj
    obtain ⟨x,hx,rfl⟩ := m.surjective i hi
    obtain ⟨y,hy,rfl⟩ := m.surjective j hj
    rw [← u.entries x hx,← u.entries y hy,h.1 x hx y hy]
  · intro h₀
    have no (i : Nat) : b.count i = 0 := by
      unfold Bag.total at h₀
      unfold Bag.count
      split <;> omega
    have n (i : Nat) (hi : i<6) : a.count i = 0 := (u.entries i hi).trans (no _)
    have m₀ : a.total = 0 := by
      change a.count 0 + a.count 1 + a.count 2 + a.count 3 + a.count 4 + a.count 5 = 0
      simp [n]
    exact u.corners.symm.trans (h.2 m₀)

theorem letter_count {i j : Nat} (hi : i<6) (hj : j<6) :
    (letter i).count j = if i=j then 1 else 0 := by
  have small (x : Nat) (hx : x<6) : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 := by omega
  rcases small i hi with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases small j hj with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem Counts.dot (m : Renaming p) {i : Nat} (hi : i<6) : Counts p (letter i) (letter (p i)) := by
  constructor
  · have h (j : Nat) : (letter j).corners = 0 := by unfold letter; split <;> rfl
    rw [h,h]
  · intro j hj
    rw [letter_count hi hj,letter_count (m.stays i hi) (m.stays j hj)]
    simp only [show p i = p j ↔ i = j from ⟨m.injective i hi j hj,congrArg p⟩]

end Negami

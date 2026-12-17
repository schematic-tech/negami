import Negami.Names

namespace Negami
set_option autoImplicit false

structure Translates (p : Nat → Nat) (a b : Reading) : Prop where
  valid : a.frame ∈ frames
  frame : b.frame = rename p a.frame
  payload : Counts p a.tally b.tally

namespace Translates
variable {p : Nat → Nat} {a b : Reading} {f : Frame}

theorem start (p : Nat → Nat) (v : f ∈ frames) :
    Translates p ⟨f,zero⟩ ⟨rename p f,zero⟩ := ⟨v,rfl,Counts.base p 0 0⟩

theorem corner (m : Renaming p) (r : Translates p a b) (bend dot : Bool) :
    Translates p (a.corner bend dot) (b.corner bend dot) := by
  have h := mem_frames_iff.mp r.valid
  constructor
  · cases bend
    · exact straight_mem r.valid
    · exact bend_mem r.valid
  · cases bend
    · simp [Reading.corner, Frame.straight, rename,r.frame]
    · simp [Reading.corner, Frame.bend,rename,r.frame,m.opposite_eq _ h.1,
        m.opposite_eq _ h.2.2.1]
  · have step : Counts p (if dot then letter a.frame.b else zero)
        (if dot then letter b.frame.b else zero) := by
      rw [r.frame]
      cases dot
      · exact Counts.base p 0 0
      · exact Counts.dot m h.2.1
    apply Counts.add r.payload
    refine ⟨rfl,?_⟩
    intro i hi
    have e := step.entries i hi
    unfold Bag.count at *
    simpa only using e

theorem markEnd (m : Renaming p) (r : Translates p a b) (code : Nat) :
    Translates p (a.markEnd code) (b.markEnd code) := by
  unfold Reading.markEnd
  split
  · exact r
  · exact corner m r _ _

theorem switched (m : Renaming p) (r : Translates p a b) :
    Translates p {a with frame := a.frame.switched} {b with frame := b.frame.switched} := by
  have h := mem_frames_iff.mp r.valid
  refine ⟨switched_mem r.valid,?_,r.payload⟩
  simp [Frame.switched,rename,r.frame,m.opposite_eq _ h.2.2.1]

theorem dots (m : Renaming p) (r : Translates p a b) (n : Nat) :
    Translates p (Reading.dots n a) (Reading.dots n b) := by
  induction n generalizing a b with
  | zero => exact r
  | succ n ih =>
    rw [Reading.dots,Reading.dots]
    exact ih (corner m r false true)

theorem link (m : Renaming p) (v : f ∈ frames) (e : Link) :
    Translates p (e.read f) (e.read (rename p f)) := by
  have r := start p v
  simp only [Link.read]
  split
  · apply dots m
    split
    · exact r
    · exact ⟨r.valid,rfl,Counts.base _ _ _⟩
  · split
    · apply markEnd m
      split
      · exact markEnd m r _
      · exact switched m (markEnd m r _)
    · exact corner m r _ _

theorem short (m : Renaming p) (v : f ∈ frames) (e : Link) (t : Turn) :
    Translates p (readStep e t f) (readStep e t (rename p f)) := by
  have r := link m v e
  cases t
  · exact r
  · exact corner m r false false
  · exact corner m r false true

theorem long (m : Renaming p) (v : f ∈ frames) (e : Link) (n : Nat) (t : Turn) :
    Translates p (readLong e n t f) (readLong e n t (rename p f)) := by
  have r := dots m (start p v) (3*n)
  have h := short m r.valid e t
  simp only [readLong,r.frame]
  exact ⟨h.valid,h.frame,Counts.add r.payload h.payload⟩

end Translates

theorem step_mem {f : Frame} (v : f ∈ frames) (e : Link) (n : Nat) (t : Turn) :
    (readLong e n t f).frame ∈ frames :=
  (Translates.long (normalization v).1 v e n t).valid

end Negami

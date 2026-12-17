import Negami.Atoms

namespace Negami
set_option autoImplicit false

def Reading.clean (r : Reading) := Reading.mk r.frame r.tally.clear

@[simp] theorem Reading.clean_history (u : Reading) (b : Bag) :
    (u.withEarlier b).clean = u.clean.withEarlier b.clear := by
  simp [Reading.clean,Reading.withEarlier]

@[simp] theorem Reading.clean_corner (u : Reading) (b d : Bool) :
    (u.corner b d).clean = u.clean.corner b d := by
  have eq := record_clear u.frame.b d
  simp only [record] at eq
  simp only [clean,corner,Bag.clear_add,eq]

@[simp] theorem Reading.clean_dots (n : Nat) (u : Reading) :
    (Reading.dots n u).clean = Reading.dots n u.clean := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih => rw [Reading.dots,Reading.dots,ih,Reading.clean_corner]

theorem Reading.from_zero (n : Nat) (f : Frame) :
    (Reading.dots n ⟨f,zero⟩).clean = Reading.dots n ⟨f,zero⟩ := by
  rw [clean_dots];rfl

theorem Reading.from_zero_tally (n : Nat) (f : Frame) :
    (Reading.dots n ⟨f,zero⟩).tally.clear = (Reading.dots n ⟨f,zero⟩).tally :=
  congrArg Reading.tally (Reading.from_zero n f)

theorem read_zero (e : Link) (t : Turn) (f : Frame) :
    readLong e 0 t f = (e.read f).turn t := by
  have same : readStep e t f = (e.read f).turn t := by cases t <;> rfl
  simp [readLong,Reading.dots,same,Reading.withEarlier]

theorem short_read (x z : Port) (b d : Bool) (f : Frame)
    (h : x ∈ [Port.y,.l,.d]) :
    (shortLink x z b d).read f = (Reading.mk f zero).corner b d := by
  simp at h
  rcases h with rfl|rfl|rfl <;> cases b <;> cases d <;>
    simp [Link.read,Link.path,Link.ordinary,shortLink] <;> rfl

theorem edge_read (x y : Nat) (b : Bool) (f : Frame) :
    (mLink x y b).read f = (((Reading.mk f zero).markEnd x).adjust b).markEnd y := by
  have h : (mLink x y b).path = false ∧ (mLink x y b).ordinary = true := by
    unfold mLink Link.path Link.ordinary mPort
    split <;> exact ⟨rfl,rfl⟩
  simp only [Link.read,h.1,h.2,Bool.false_eq_true,↓reduceIte]
  cases b <;> rfl

theorem path_read (a b : Bool) (n : Nat) (f : Frame) :
    (readLong (pathLink a b n true) (removed n) .skip f).clean =
      Reading.dots (n + Rim.extra a b) ⟨f,zero⟩ := by
  let v := Reading.dots (3*removed n) ⟨f,zero⟩
  have part (s : Frame) : (readStep (pathLink a b n true) .skip s).clean =
      Reading.dots (keep n + Rim.extra a b) ⟨s,zero⟩ := by
    have h : (pathLink a b n true).path = true := by cases a <;> rfl
    have k : (if (pathLink a b n true).src = .q ∧ (pathLink a b n true).dst = .q
        then 1 else 0) = Rim.extra a b := by cases a <;> cases b <;> rfl
    simp only [readStep,Link.read,h,k,↓reduceIte,Reading.clean_dots]
    split <;> rfl
  change ((readStep _ _ v.frame).withEarlier v.tally).clean = _
  rw [Reading.clean_history,part]
  have zz : v.tally.clear = v.tally := Reading.from_zero_tally _ _
  have eq : (Reading.mk v.frame zero).withEarlier v.tally = v := by simp [Reading.withEarlier]
  rw [zz,← dots_earlier,eq]
  have len : n + Rim.extra a b = 3 * removed n + (keep n + Rim.extra a b) := by
    have := (decomposition n).1
    omega
  rw [len,dots_add (3*removed n)]

theorem turn_dots {n : Nat} (num : n=0 ∨ n=1) (u : Reading) :
    u.turn (Rim.interiorTurn n) = Reading.dots n u := by
  rcases num with rfl|rfl <;> rfl

theorem turn_mm (b : Bool) (u : Reading) :
    u.turn (Rim.mmTurn b) = u.corner false b := by cases b <;> rfl

theorem end_corner (b : Bool) (u : Reading) :
    u.markEnd (1+b.toNat) = u.corner false b := by cases b <;> rfl

end Negami

import Negami.Reading

namespace Negami.Rim
set_option autoImplicit false
variable {A : Type} (Q : Rim A)

-- Each type is indexed at a particular ray. E uses its one shared
-- ray, R its one nontriangular corner, Y its chosen triangular corner.
def S (d : A) := Q.T d ∧ Q.T (Q.l d)
def M (d : A) := ¬Q.T d ∧ ¬Q.T (Q.l d)
def E (d : A) := Q.S d ∧ ¬Q.T (Q.r d) ∧ ¬Q.T (Q.h d)
def R (d : A) := ¬Q.T d ∧ Q.T (Q.r d) ∧ Q.T (Q.h d) ∧ Q.T (Q.l d)
def Y (d : A) := Q.T d ∧ ¬Q.T (Q.l d) ∧ ¬Q.T (Q.r d)

-- If all four corners are straight and none triangular, choose
-- the opposite pair containing the dot.
def C (d : A) := ¬Q.T (Q.l d) ∧ ¬Q.T (Q.r d) ∧
  (Q.T d ∨ Q.T (Q.h d) ∨ (Q.bent d = false ∧
    (Q.bent (Q.r d) = true ∨ Q.dot d = true ∨ Q.dot (Q.h d) = true)))
def U (d : A) := Q.C d ∧ ¬Q.T d

variable {d : A}

@[simp] theorem shared_e (d : A) : Q.S (Q.e d) ↔ Q.S d := by simp [S, and_comm]
@[simp] theorem ordinary_e (d : A) : Q.M (Q.e d) ↔ Q.M d := by simp [M, and_comm]
@[simp] theorem chosen_h (d : A) : Q.C (Q.h d) ↔ Q.C d := by
  simp only [C,lh,rh,hh,bent_h,bent_l]
  grind

theorem one_dot (d : A) : (Q.dot d).toNat + (Q.dot (Q.r d)).toNat +
    (Q.dot (Q.h d)).toNat + (Q.dot (Q.l d)).toNat = 1 := Q.one d

theorem not_full (s : Q.S d) (a : Q.T (Q.r d)) (b : Q.T (Q.h d)) : False := by
  have h := Q.one_dot d
  simp [Q.no_dot s.1,Q.no_dot s.2,Q.no_dot a,Q.no_dot b] at h

theorem shared_plain (s : Q.S d) : Q.bent (Q.r d) = false := by
  rw [← Q.bent_l,Q.triangle_plain s.2]

theorem shared_opp (s : Q.S d) : Q.bent (Q.h d) = false := by
  rw [Q.bent_h,Q.triangle_plain s.1]

theorem end_dot (w : Q.E d) : (Q.dot (Q.r d)).toNat + (Q.dot (Q.h d)).toNat = 1 := by
  simpa [Q.no_dot w.1.1, Q.no_dot w.1.2] using Q.one_dot d

theorem end_M (w : Q.E d) : Q.M (Q.h d) := by simp [M,w.2.1,w.2.2]

theorem inside_dot (w : Q.R d) : Q.dot d = true := by
  have h := Q.one_dot d
  simpa [Q.no_dot w.2.1,Q.no_dot w.2.2.1,Q.no_dot w.2.2.2] using h

theorem inside_plain (w : Q.R d) : Q.bent d = false := by
  rw [← Q.bent_h,Q.triangle_plain w.2.2.1]

theorem chosen_tip (w : Q.Y d) : Q.C d := ⟨w.2.1,w.2.2,.inl w.1⟩
theorem chosen_cases (w : Q.C d) : Q.Y d ∨ Q.U d := by
  by_cases t : Q.T d
  · exact .inl ⟨t,w.1,w.2.1⟩
  · exact .inr ⟨w,t⟩

theorem chosen_plain (w : Q.C d) : Q.bent d = false := by
  rcases w.2.2 with t|t|t
  · exact Q.triangle_plain t
  · simpa using Q.triangle_plain t
  · exact t.1

theorem pair_exclusive (w : Q.C d) (u : Q.C (Q.l d)) : False := by
  have a := Q.chosen_plain w
  have b := Q.chosen_plain u
  have z := Q.one_dot d
  simp only [C, ll,rl,hl,bent_l] at w u
  rw [bent_l] at b
  simp [a,b,u.1,u.2.1] at w
  have n := w
  simp [a,b,w.1,w.2.1] at u
  rcases n.2.2 with t|t <;> rcases u.2.2 with v|v <;>
    simp [t,v] at z <;> omega

theorem mm_left (w : Q.U d) : Q.M d := ⟨w.2,w.1.1⟩
theorem mm_right (w : Q.U d) : Q.M (Q.r d) := ⟨w.1.2.1,by rw [lr];exact w.2⟩

theorem m_cases (w : Q.M d) : Q.U d ∨ Q.U (Q.l d) ∨ Q.E (Q.h d) := by
  by_cases b : Q.T (Q.r d)
  · by_cases c : Q.T (Q.h d)
    · right; right
      simp [E,S,b,c,w.1,w.2]
    · right; left
      simp [U,C,b,c,w.1,w.2]
  by_cases c : Q.T (Q.h d)
  · left
    simp [U,C,b,c,w.1,w.2]
  have z := Q.one_dot d
  simp [U,C,E,S,b,c,w.1,w.2]
  cases a : Q.bent d
  · cases k : Q.bent (Q.r d)
    · simp
      cases s : Q.dot d <;> cases t : Q.dot (Q.h d) <;> simp [s,t] at z ⊢
      cases u : Q.dot (Q.l d) <;> cases v : Q.dot (Q.r d) <;> simp_all
    · simp
  · simp [Q.bent_next a]

theorem exterior_cases (w : ¬Q.T d) :
    Q.U d ∨ Q.C (Q.l d) ∨ Q.E (Q.h d) ∨ Q.E (Q.l d) ∨ Q.R d := by
  by_cases a : Q.T (Q.l d)
  · by_cases b : Q.T (Q.h d)
    · by_cases c : Q.T (Q.r d)
      · exact .inr (.inr (.inr (.inr ⟨w,c,b,a⟩)))
      · right;right;right;left
        simp [E,S,w,a,b,c]
    · right;left
      simp [C,a,b,w]
  rcases Q.m_cases (d:=d) ⟨w,a⟩ with t|t|t
  · exact .inl t
  · exact .inr (.inl t.1)
  · exact .inr (.inr (.inl t))

theorem tip_out (w : Q.Y d) : ¬ Q.R (Q.l d) := by
  intro k
  exact w.2.2 (by simpa using k.2.2.1)
theorem tip_in (w : Q.Y d) : ¬ Q.R (Q.r d) := by
  intro k
  exact w.2.1 (by simpa using k.2.2.1)
theorem end_out (w : Q.E d) : ¬ Q.R (Q.h d) := fun k => w.2.1 (by simpa using k.2.2.2)
theorem end_in (w : Q.E d) : ¬ Q.R (Q.r d) := fun k => w.2.2 k.2.1

end Negami.Rim

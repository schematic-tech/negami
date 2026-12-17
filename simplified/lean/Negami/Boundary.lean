import Negami.Split

namespace Negami.Rim
set_option autoImplicit false
variable {A : Type} (Q : Rim A)

-- The trace from an outgoing boundary ray to an incoming one, with
-- exactly n nonterminal positions between its ends.
inductive Pass : A → Nat → A → Prop where
| edge (x : A) : Pass x 0 (Q.e x)
| step {x y : A} {n : Nat} : Q.R (Q.e x) →
    Pass (Q.r (Q.e x)) n y → Pass x (n+1) y

namespace Pass
variable {Q} {x y z : A} {n m : Nat}

theorem direct (eq : Q.e x = y) : Q.Pass x 0 y := eq ▸ Pass.edge x

theorem more (h : Q.e x = y) (t : Q.R y) (p : Q.Pass (Q.r y) n z) :
    Q.Pass x (n+1) z := by
  subst y
  exact step t p

theorem extend (p : Q.Pass x n y) (t : Q.R y) :
    Q.Pass x (n+1) (Q.e (Q.r y)) := by
  induction p with
  | edge => exact .step t (.edge _)
  | step h _ ih => exact .step h (ih t)

theorem finish (p : Q.Pass x n y) (q : Q.Pass x m z)
    (hy : ¬Q.R y) (hz : ¬Q.R z) : y = z ∧ n = m := by
  induction p generalizing m with
  | edge =>
    cases q with
    | edge => exact ⟨rfl,rfl⟩
    | step u _ => exact False.elim (hy u)
  | step t _ ih =>
    cases q with
    | edge => exact False.elim (hz t)
    | step _ h =>
      have a := ih h hy
      exact ⟨a.1,congrArg Nat.succ a.2⟩

end Pass

variable {d : A}

theorem wing (t : Q.T d) :
    Q.Y (Q.f d) ↔ ¬Q.T (Q.r d) ∧ ¬Q.T (Q.h (Q.e d)) := by
  have h : Q.T (Q.l (Q.f d)) ↔ Q.T (Q.r d) := Q.tle (Q.r d)
  simp only [Y,tf,h,Q.third t,te,ll,t,true_and]

theorem interior_left (s : Q.S d) (p : Q.T (Q.r d)) : Q.R (Q.h d) := by
  simp [R,s.1,s.2,p]
  exact Q.not_full s p

theorem interior_right (s : Q.S d) (m : Q.T (Q.h d)) : Q.R (Q.r d) := by
  have h : ¬Q.T (Q.r d) := fun p => Q.not_full s p m
  simp [R,s.1,s.2,m,h]

abbrev End := {d : A // Q.E d}

noncomputable section
open scoped Classical

-- True means the short side of this end goes from y to e.
def forward (s : Q.End) : Bool := decide (¬Q.T (Q.h (Q.e s.val)))

def tip (s : Q.End) : A :=
  if Q.forward s then Q.f s.val else Q.f (Q.e s.val)

def outer (s : Q.End) : A := if Q.forward s then Q.l s.val else Q.tip s
def inner (s : Q.End) : A := if Q.forward s then Q.r (Q.tip s) else Q.r s.val

theorem front (s : Q.End) :
    Q.forward s = true ↔ ¬Q.T (Q.h (Q.e s.val)) := by simp [forward]

theorem back (s : Q.End) :
    Q.forward s = false ↔ Q.T (Q.h (Q.e s.val)) := by simp [forward]

theorem opp_shared (s : Q.End) : Q.S (Q.e s.val) := (Q.shared_e _).mpr s.property.1

theorem is_tip (s : Q.End) : Q.Y (Q.tip s) := by
  unfold tip
  split
  · rename_i u
    exact (Q.wing s.property.1.1).mpr ⟨s.property.2.1,(Q.front _).mp u⟩
  · rename_i u
    have h := (Q.back _).mp (Bool.eq_false_iff.mpr u)
    exact (Q.wing (Q.opp_shared s).1).mpr
      ⟨fun p => Q.not_full (Q.opp_shared s) p h,by rw [ee];exact s.property.2.2⟩

theorem short_forward {s : Q.End} (h : Q.forward s = true) :
    Q.Pass (Q.tip s) 0 (Q.r s.val) := .direct (by simp [tip,h])

theorem short_back {s : Q.End} (h : Q.forward s = false) :
    Q.Pass (Q.l s.val) 0 (Q.r (Q.tip s)) :=
  .direct (by simp [tip,h,Q.third (Q.opp_shared s).1])

theorem different {s t : Q.End} (a : Q.forward s = true) (b : Q.forward t = false)
    (eq : Q.tip s = Q.tip t) : False := by
  simp only [tip,a,b,Bool.false_eq_true,↓reduceIte] at eq
  exact s.property.2.2 (Q.inj_f eq ▸ (Q.back t).mp b)

theorem tip_inj : Function.Injective Q.tip := by
  intro s t eq
  cases a : Q.forward s <;> cases b : Q.forward t
  · simp only [tip,a,b,Bool.false_eq_true,↓reduceIte] at eq
    exact Subtype.ext (Q.inj_e (Q.inj_f eq))
  · exact False.elim (Q.different b a eq.symm)
  · exact False.elim (Q.different a b eq)
  · simp only [tip,a,b,↓reduceIte] at eq
    exact Subtype.ext (Q.inj_f eq)

theorem tip_not_end (s t : Q.End) : Q.tip s ≠ t.val :=
  fun e => (Q.is_tip s).2.1 (e.symm ▸ t.property.1.2)

theorem inner_inj : Function.Injective Q.inner := by
  intro s t eq
  cases a : Q.forward s <;> cases b : Q.forward t <;>
    simp only [inner,a,b,Bool.false_eq_true,↓reduceIte] at eq
  · exact Subtype.ext (Q.inj_r eq)
  · exact False.elim (Q.tip_not_end t s (Q.inj_r eq.symm))
  · exact False.elim (Q.tip_not_end s t (Q.inj_r eq))
  · exact Q.tip_inj (Q.inj_r eq)

theorem inner_external (s : Q.End) : ¬Q.R (Q.inner s) := by
  unfold inner
  split
  · exact Q.tip_in (Q.is_tip s)
  · exact Q.end_in s.property

theorem inner_free (s : Q.End) : ¬Q.T (Q.inner s) := by
  unfold inner
  split
  · exact (Q.is_tip s).2.2
  · exact s.property.2.1

theorem outer_boundary (s : Q.End) : Q.T (Q.outer s) ∧ ¬Q.T (Q.l (Q.outer s)) := by
  unfold outer
  split
  · exact ⟨s.property.1.2,by rw [ll];exact s.property.2.2⟩
  · exact ⟨(Q.is_tip s).1,(Q.is_tip s).2.1⟩

end
end Negami.Rim

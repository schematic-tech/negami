import Negami.Boundary

namespace Negami.Rim
set_option autoImplicit false
noncomputable section

variable {A : Type} (Q : Rim A)

-- A frontier is a directed shared edge. One of the two incident
-- triangles has already been visited. Its third vertex is f d.
-- L and J indicate which end already has a second shared edge.
def L (d : A) := Q.S d ∧ Q.T (Q.r d) ∧ ¬Q.T (Q.h (Q.e d))
def J (d : A) := Q.S d ∧ ¬Q.T (Q.r d) ∧ Q.T (Q.h (Q.e d))

inductive Move : A → A → Prop where
| left {d : A} : Q.J d → Q.T (Q.h d) → Move d (Q.l d)
| right {d : A} : Q.L d → Q.T (Q.r (Q.e d)) → Move d (Q.f (Q.e d))

variable {d : A}

theorem move_left (s : Q.S d) (a : Q.T (Q.h d)) (b : ¬Q.T (Q.r (Q.e d))) :
    Q.L (Q.l d) := by
  have g := (Q.shared_e _).mpr s
  refine ⟨⟨s.2,by rw [ll];exact a⟩,by rw [rl];exact s.1,?_⟩
  have z : Q.r (Q.f (Q.e d)) = Q.e (Q.l d) := by rw [Q.third g.1,ee]
  rw [← z,hr]
  exact mt (Q.tle _).mp b

theorem move_right (s : Q.S d) (a : ¬Q.T (Q.h d)) (b : Q.T (Q.r (Q.e d))) :
    Q.J (Q.f (Q.e d)) := by
  have g := (Q.shared_e _).mpr s
  unfold J S
  have z : Q.T (Q.l (Q.f (Q.e d))) := (Q.tle _).mpr b
  simp only [z,tf,Q.third g.1,ee,te,ll,ef,hr]
  exact ⟨⟨s.2,trivial⟩,a,g.2⟩

theorem different_state (a : Q.L d) (b : Q.J d) : False := b.2.1 a.2.1

theorem reaches_L (a : Q.J d) (h : Q.T (Q.h d)) : Q.L (Q.l d) :=
  Q.move_left a.1 h (fun p => Q.not_full ((Q.shared_e _).mpr a.1) p a.2.2)

theorem reaches_J (a : Q.L d) (h : Q.T (Q.r (Q.e d))) : Q.J (Q.f (Q.e d)) :=
  Q.move_right a.1 (Q.not_full a.1 a.2.1) h

theorem predecessor {x y z : A} (a : Q.Move x z) (b : Q.Move y z) : x = y := by
  cases a with
  | left j h =>
    generalize eq : Q.l x = i at b
    have g := Q.reaches_L j h
    rw [eq] at g
    cases b with
    | left => exact Q.inj_l eq
    | right k u => exact False.elim (Q.different_state g (Q.reaches_J k u))
  | right k u =>
    generalize eq : Q.f (Q.e x) = i at b
    have g := Q.reaches_J k u
    rw [eq] at g
    cases b with
    | left j h => exact False.elim (Q.different_state (Q.reaches_L j h) g)
    | right => exact Q.inj_e (Q.inj_f eq)

-- Keep the two boundary traces simultaneously. A move adds a single
-- dotted internal position to the indicated side.
def finish_L (d : A) : Prop := ∃ (t : Q.End) (n : Nat),
  Q.Pass (Q.e (Q.h d)) (n+1) (Q.inner t) ∧
  Q.Pass (Q.outer t) (n + (!Q.forward t).toNat) (Q.e (Q.l (Q.e d)))

def finish_J (d : A) : Prop := ∃ (t : Q.End) (n : Nat),
  Q.Pass (Q.e (Q.r d)) (n + (Q.forward t).toNat) (Q.inner t) ∧
  Q.Pass (Q.outer t) (n+1) (Q.e (Q.h (Q.e d)))

theorem last_L (a : Q.L d) (end_here : ¬Q.T (Q.r (Q.e d))) : Q.finish_L d := by
  let s : Q.End := ⟨Q.e d,(Q.shared_e _).mpr a.1,end_here,a.2.2⟩
  have dir : Q.forward s = true := (Q.front s).mpr (by
    change ¬ Q.T (Q.h (Q.e (Q.e d)))
    rw [ee]
    exact Q.not_full a.1 a.2.1)
  refine ⟨s,0,?_,?_⟩
  · apply Pass.more (Q.ee _) (Q.interior_left a.1 a.2.1)
    apply Pass.direct
    simp [inner,tip,dir,s]
    rw [Q.third s.property.1.1]
    simp [s]
  · simp only [outer,dir,↓reduceIte]
    exact .edge _

theorem last_J (a : Q.J d) (end_here : ¬Q.T (Q.h d)) : Q.finish_J d := by
  let s : Q.End := ⟨d,a.1,a.2.1,end_here⟩
  have dir : Q.forward s = false := (Q.back s).mpr a.2.2
  refine ⟨s,0,?_,?_⟩
  · simp only [inner,dir,Bool.false_eq_true,↓reduceIte]
    exact .direct (Q.ee _)
  · apply Pass.more (y := Q.r (Q.e d)) _ (Q.interior_right ((Q.shared_e _).mpr a.1) a.2.2)
    · exact .edge _
    · simp only [outer,tip,dir,Bool.false_eq_true,↓reduceIte,ef]
      rfl

theorem grow_J (a : Q.J d) (next : Q.finish_L (Q.l d)) : Q.finish_J d := by
  obtain ⟨t,n,p,q⟩ := next
  have g := (Q.shared_e _).mpr a.1
  have z : Q.r (Q.f (Q.e d)) = Q.e (Q.l d) := by rw [Q.third g.1,ee]
  rw [hl] at p
  rw [← z,lr,ef] at q
  have v := q.extend (Q.interior_right g a.2.2)
  rw [rr] at v
  refine ⟨t,n + (!Q.forward t).toNat,?_,v⟩
  cases e : Q.forward t <;> simpa [e] using p

theorem grow_L (a : Q.L d) (next : Q.finish_J (Q.f (Q.e d))) : Q.finish_L d := by
  obtain ⟨t,n,p,q⟩ := next
  have g := (Q.shared_e _).mpr a.1
  rw [Q.third g.1,ee,ee] at p
  rw [ef,hr] at q
  have v := Pass.more (Q.ee _) (Q.interior_left a.1 a.2.1) (by rw [rh]; exact p)
  refine ⟨t,n+(Q.forward t).toNat,v,?_⟩
  cases e : Q.forward t <;> simpa [e] using q

theorem strip (start : ∀ i, ¬Q.Move i d) :
    (Q.L d → Q.finish_L d) ∧ (Q.J d → Q.finish_J d) := by
  let bad (i : A) := (Q.L i ∧ ¬ Q.finish_L i) ∨ (Q.J i ∧ ¬ Q.finish_J i)
  have move (i : A) (b : bad i) : ∃ j, Q.Move i j ∧ bad j := by
    rcases b with ⟨a,h⟩|⟨a,h⟩
    · by_cases t : Q.T (Q.r (Q.e i))
      · exact ⟨_,.right a t,.inr ⟨Q.reaches_J a t,mt (Q.grow_L a) h⟩⟩
      exact False.elim (h (Q.last_L a t))
    · by_cases t : Q.T (Q.h i)
      · exact ⟨_,.left a t,.inl ⟨Q.reaches_L a t,mt (Q.grow_J a) h⟩⟩
      exact False.elim (h (Q.last_J a t))
  have h := finite_descent Q.finite Q.Move Q.predecessor bad move start
  exact ⟨fun a => Classical.byContradiction (fun k => h (.inl ⟨a,k⟩)),
    fun a => Classical.byContradiction (fun k => h (.inr ⟨a,k⟩))⟩

end
end Negami.Rim

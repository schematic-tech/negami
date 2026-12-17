import Negami.Strip

namespace Negami.Rim
set_option autoImplicit false
noncomputable section
variable {A : Type} (Q : Rim A)

def extra (a b : Bool) : Nat := (!a && b).toNat

def Connect (s t : Q.End) (n : Nat) : Prop :=
  Q.Pass (Q.outer s) (n + extra (Q.forward s) (Q.forward t)) (Q.inner t) ∧
  Q.Pass (Q.outer t) (n + extra (Q.forward t) (Q.forward s)) (Q.inner s)

theorem double {s : Q.End} (a : Q.forward s = true)
    (b : ¬Q.T (Q.r (Q.e s.val))) : ∃ t n, Q.Connect s t n := by
  let t : Q.End := ⟨_,Q.opp_shared s,b,(Q.front s).mp a⟩
  have h : Q.forward t = true := (Q.front t).mpr (by
    change ¬ Q.T (Q.h (Q.e (Q.e s.val)))
    rw [ee];exact s.property.2.2)
  refine ⟨t,0,?_⟩
  simp only [Connect,outer,inner,tip,h,a,↓reduceIte]
  exact ⟨.direct (by rw [Q.third t.property.1.1];simp [t]),
    .direct (by rw [Q.third s.property.1.1])⟩

theorem from_front {s : Q.End} (a : Q.forward s = true)
    (b : Q.T (Q.r (Q.e s.val))) : ∃ t n, Q.Connect s t n := by
  have j := Q.move_right s.property.1 s.property.2.2 b
  have none (x : A) (step : Q.Move x (Q.f (Q.e s.val))) : False := by
    generalize eq : Q.f (Q.e s.val) = y at step j
    cases step with
    | left k u => exact Q.different_state (Q.reaches_L k u) j
    | right k _ =>
      have e := Q.inj_e (Q.inj_f eq)
      exact s.property.2.1 (e.symm ▸ k.2.1)
  obtain ⟨t,n,u,v⟩ := (Q.strip none).2 j
  rw [Q.third (Q.opp_shared s).1,ee,ee] at u
  rw [ef,hr,← Q.third s.property.1.1] at v
  refine ⟨t,n+(Q.forward t).toNat,?_,?_⟩
  · simpa [outer,a,extra] using u
  · cases Q.forward t <;> simp [extra,inner,tip,a] <;> exact v

theorem from_back {s : Q.End} (a : Q.forward s = false) : ∃ t n, Q.Connect s t n := by
  have b := (Q.back s).mp a
  have i := Q.move_left (Q.opp_shared s) b (by rw [ee];exact s.property.2.1)
  have none (x : A) (step : Q.Move x (Q.l (Q.e s.val))) : False := by
    generalize eq : Q.l (Q.e s.val) = y at step i
    cases step with
    | left k _ =>
      have u := Q.inj_l eq
      rw [← u] at k
      exact s.property.2.2 (by simpa using k.2.2)
    | right k u => exact Q.different_state i (Q.reaches_J k u)
  obtain ⟨t,n,u,v⟩ := (Q.strip none).1 i
  rw [hl] at u
  rw [← Q.third s.property.1.1,lr,ef] at v
  refine ⟨t,n+(!Q.forward t).toNat,?_,?_⟩
  · cases Q.forward t <;> simp [extra,outer,tip,a] <;> exact u
  · simpa [inner,a,extra] using v

theorem joins (s : Q.End) : ∃ t n, Q.Connect s t n := by
  cases a : Q.forward s
  · exact Q.from_back a
  by_cases b : Q.T (Q.r (Q.e s.val))
  · exact Q.from_front a b
  exact Q.double a b

theorem connect_unique {s t u : Q.End} {n m : Nat} (a : Q.Connect s t n)
    (b : Q.Connect s u m) : t = u ∧ n = m := by
  obtain ⟨e,k⟩ := a.1.finish b.1 (Q.inner_external t) (Q.inner_external u)
  have h := Q.inner_inj e
  subst u
  exact ⟨rfl,Nat.add_right_cancel k⟩

def far (s : Q.End) : Q.End := (Q.joins s).choose
def length (s : Q.End) : Nat := (Q.joins s).choose_spec.choose

theorem link (s : Q.End) : Q.Connect s (Q.far s) (Q.length s) :=
  (Q.joins s).choose_spec.choose_spec

theorem far_properties (s : Q.End) :
    Q.far (Q.far s) = s ∧ Q.length (Q.far s) = Q.length s :=
  Q.connect_unique (Q.link (Q.far s)) ⟨(Q.link s).2,(Q.link s).1⟩

@[simp] theorem far_far (s : Q.End) : Q.far (Q.far s) = s := (Q.far_properties s).1
@[simp] theorem length_far (s : Q.End) : Q.length (Q.far s) = Q.length s :=
  (Q.far_properties s).2

end
end Negami.Rim

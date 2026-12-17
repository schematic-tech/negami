import Negami.Pair

namespace Negami.Rim
set_option autoImplicit false
noncomputable section
variable {A : Type} (Q : Rim A)

def Free (d : A) : Prop := Q.Y d ∧ ∀ s : Q.End, d ≠ Q.tip s

-- A triple has either all direct sides, or one internal position
-- on each side. Its orientation is the one seen from the exterior.
structure Triple (a b c : A) (n : Nat) : Prop where
  count : n = 0 ∨ n = 1
  one : Q.Free a
  two : Q.Free b
  three : Q.Free c
  ab : Q.Pass a n (Q.r b)
  bc : Q.Pass b n (Q.r c)
  ca : Q.Pass c n (Q.r a)

variable {a b c d : A} {n : Nat}

theorem Triple.rotate {Q : Rim A} (u : Q.Triple a b c n) : Q.Triple b c a n :=
  ⟨u.count,u.two,u.three,u.one,u.bc,u.ca,u.ab⟩

theorem single_tip (h : Q.Y (Q.f d)) (k : Q.Y d) : Q.Free (Q.f d) := by
  refine ⟨h,fun s eq => ?_⟩
  unfold tip at eq
  split at eq
  · exact k.2.1 (by rw [Q.inj_f eq];exact s.property.1.2)
  · exact k.2.1 (by rw [Q.inj_f eq];exact (Q.opp_shared s).2)

theorem single (u : Q.Y (Q.f d)) (t : Q.T d) (h : ¬Q.T (Q.l d)) :
    Q.Triple (Q.f d) d (Q.l (Q.e d)) 0 := by
  have p := (Q.wing t).mp u
  have k : Q.Y d := ⟨t,h,p.1⟩
  have j : Q.Y (Q.l (Q.e d)) := by simp [Y,t,p.2,h]
  have e : Q.f (Q.l (Q.e d)) = d := by simp
  exact ⟨.inl rfl,Q.single_tip u k, e ▸ Q.single_tip (e.symm ▸ k) j,
    by rw [← Q.triangle t] at j ⊢;exact Q.single_tip j u,
    .direct (Q.ef d),.direct (by rw [rl]),.direct (Q.third t).symm⟩

def Core (d : A) := Q.S d ∧ Q.T (Q.r d) ∧ Q.T (Q.r (Q.f d))

theorem core_next (h : Q.Core d) : Q.Core (Q.f d) := by
  refine ⟨⟨(Q.tf _).mpr h.1.1,(Q.tle _).mpr h.2.1⟩,h.2.2,?_⟩
  rw [Q.triangle h.1.1,rl]
  exact (Q.te d).mpr h.1.2

theorem bud (h : Q.Core d) : Q.Free (Q.f (Q.e d)) := by
  have p := Q.core_next (Q.core_next h)
  have s := (Q.shared_e _).mpr h.1
  have t : ¬Q.T (Q.r (Q.e d)) := by
    have e := Q.not_full p.1 p.2.1
    rw [Q.triangle h.1.1,hl] at e
    exact e
  refine ⟨(Q.wing s.1).mpr ⟨t,by rw [ee];exact Q.not_full h.1 h.2.1⟩,fun i eq => ?_⟩
  unfold tip at eq
  split at eq
  · have v := h.2.2
    rw [Q.third h.1.1,te,ll,Q.inj_f eq] at v
    exact i.property.2.2 v
  · have e := Q.inj_e (Q.inj_f eq)
    exact i.property.2.1 (e ▸ h.2.1)

theorem across_core (h : Q.Core d) :
    Q.Pass (Q.f (Q.e (Q.f d))) 1 (Q.r (Q.f (Q.e d))) := by
  apply Pass.more (y:=Q.h d) _ (Q.interior_left h.1 h.2.1)
  · exact .direct (by rw [rh,Q.third ((Q.shared_e _).mpr h.1).1,ee])
  · rw [ef,ef,rr]

theorem ring (h : Q.Core d) : Q.Triple (Q.f (Q.e d))
    (Q.f (Q.e (Q.f (Q.f d)))) (Q.f (Q.e (Q.f d))) 1 := by
  have k := Q.core_next h
  have j := Q.core_next k
  have t := Q.across_core j
  rw [show Q.f (Q.f (Q.f d)) = d from h.1.1] at t
  exact ⟨.inr rfl,Q.bud h,Q.bud j,Q.bud k,t,Q.across_core k,Q.across_core h⟩

theorem tip_classification (u : Q.Y a) :
    (∃ s : Q.End, a = Q.tip s) ∨ ∃ b c n, Q.Triple a b c n := by
  suffices ∀ i, Q.T i → Q.Y (Q.f i) →
      (∃ s : Q.End, Q.f i = Q.tip s) ∨ ∃ b c n, Q.Triple (Q.f i) b c n by
    have e : Q.f (Q.l (Q.e a)) = a := by simp
    simpa using this (Q.l (Q.e a)) ((Q.tle _).mpr u.1) (e.symm ▸ u)
  intro i t p
  by_cases b : Q.T (Q.l i)
  · have s : Q.S i := ⟨t,b⟩
    have k := (Q.wing t).mp p
    by_cases z : Q.T (Q.h i)
    · by_cases w : Q.T (Q.r (Q.e i))
      · have g : Q.Core (Q.e i) := ⟨(Q.shared_e _).mpr s,w,by
          rw [Q.third ((Q.shared_e _).mpr s).1,ee,te,ll]; exact z⟩
        have r := Q.ring g
        rw [ee] at r
        exact .inr ⟨_,_,_,r⟩
      · let v : Q.End := ⟨Q.e i,(Q.shared_e _).mpr s,w,k.2⟩
        have dir : Q.forward v = false := (Q.back v).mpr (by simp [v,z])
        exact .inl ⟨v,by rw [tip,dir];simp [v]⟩
    · let v : Q.End := ⟨i,s,k.1,z⟩
      have dir : Q.forward v = true := (Q.front v).mpr k.2
      exact .inl ⟨v,by rw [tip,dir];rfl⟩
  exact .inr ⟨_,_,_,Q.single p t b⟩

end
end Negami.Rim

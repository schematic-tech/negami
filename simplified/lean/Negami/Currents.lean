import Negami.Totals

namespace Negami
set_option autoImplicit false
noncomputable section
open scoped Classical

variable {A : Type} {xs : List A} {x y : A} {r e k : A → A} {w : A → Int}

/-- Each edge has either kept its two darts paired, or has been
deleted by making each dart a fixed point. -/
structure Restriction (k e : A → A) : Prop where
  twice : ∀ i, k (k i) = i
  parts : ∀ i, k i = i ∨ k i = e i

theorem injective_of_twice (twice : ∀ i, k (k i) = i) : Function.Injective k := by
  intro i j h
  rw [← twice i,← twice j,h]

theorem Restriction.insert (a : Restriction k e) (full : ∀ i, e (e i) = i)
    (f : k x = x) (xy : e x = y) : Restriction (swap x y ∘ k) e := by
  have u : e y = x := xy ▸ full x
  have g : k y = y := by
    rcases a.parts y with h|h
    · exact h
    rw [u] at h
    have j := a.twice y
    rw [h,f] at j
    exact h.trans j
  have same {i : A} (n : i ≠ x) (m : i ≠ y) : (swap x y ∘ k) i = k i :=
    swap_else (fun t => n (injective_of_twice a.twice (t.trans f.symm)))
      (fun t => m (injective_of_twice a.twice (t.trans g.symm)))
  constructor
  · intro i
    by_cases h : i = x
    · simp [h,f,g]
    by_cases j : i = y
    · simp [j,g,f]
    rw [same h j,Function.comp_apply,a.twice,swap_else h j]
  · intro i
    by_cases h : i = x
    · exact .inr (by simp [h,f,xy])
    by_cases j : i = y
    · exact .inr (by simp [j,g,u])
    rw [same h j]
    exact a.parts i

structure Circulation (xs : List A) (r e : A → A) (w : A → Int) : Prop where
  anti : ∀ i, w (e i) = -w i
  conserved : ∀ S, Fixed r S → total xs (restrict w S) = 0

-- We only count contributions at darts which have become fixed.
def erased (w : A → Int) (k : A → A) (i : A) : Int := if k i = i then w i else 0

def ZeroFlux (xs : List A) (r k : A → A) (w : A → Int) :=
  ∀ S, Fixed (k ∘ r) S → total xs (restrict (erased w k) S) = 0

theorem Circulation.component (h : Circulation xs r e w) (all : Enumeration xs)
    (a : Restriction k e) {U : A → Prop} (closed : Joint r k U) :
    total xs (restrict (erased w k) U) = 0 := by
  let q (i : A) := restrict w U i - restrict (erased w k) U i
  have pair (i : A) : q (k i) = -q i := by
    by_cases eq : k i = i
    · simp [eq,q,erased,restrict]
    have u : w (k i) = -w i := ((congrArg w ((a.parts i).resolve_left eq))).trans (h.anti i)
    have m : i ≠ k i := Ne.symm eq
    simp [q,restrict,closed.2 i,erased,a.twice,eq,m,u]
    split <;> omega
  have s := total_cancel all (injective_of_twice a.twice) pair
  unfold q at s
  rw [total_sub,h.conserved _ closed.1] at s
  omega

theorem Circulation.edge (h : Circulation xs r e w) (all : Enumeration xs)
    (a : Restriction k e) (full : ∀ i, e (e i) = i) (f : k x = x) (xy : e x = y) (ne : x ≠ y)
    {U : A → Prop} (eq : U x ↔ U y) :
    total xs (restrict (erased w k) U) =
      total xs (restrict (erased w (swap x y ∘ k)) U) := by
  let q (i : A) := restrict (erased w k) U i - restrict (erased w (swap x y ∘ k)) U i
  have g : k y = y := by
    by_cases t : k y = y
    · exact t
    have j : e y = x := xy ▸ full x
    have b := a.twice y
    rw [(a.parts y).resolve_left t,j,f] at b
    exact False.elim (ne b)
  have one : q y = - q x := by
    have v : w y = -w x := xy ▸ h.anti x
    simp [q,restrict,eq,erased,f,g,ne,Ne.symm ne,v]
    split <;> omega
  have pair (i : A) : q (swap x y i) = - q i := by
    by_cases b : i = x
    · rw [b,swap_left,one]
    by_cases c : i = y
    · rw [c,swap_right,one,Int.neg_neg]
    have kx : k i ≠ x := fun v => b (injective_of_twice a.twice (v.trans f.symm))
    have ky : k i ≠ y := fun v => c (injective_of_twice a.twice (v.trans g.symm))
    rw [swap_else b c]
    simp [q,restrict,erased,swap_else kx ky]
  have s := total_cancel all (injective_of_twice (swap_twice x y)) pair
  unfold q at s
  rw [total_sub] at s
  omega

theorem Circulation.remove_one (h : Circulation xs r e w) (all : Enumeration xs)
    (a : Restriction k e) (full : ∀ i, e (e i) = i)
    (f : k x = x) (xy : e x = y) (ne : x ≠ y)
    (cut : ¬ Same (Fixed (k ∘ r)) x y → ¬ Same (Joint r k) x y)
    (prev : ZeroFlux xs r (swap x y ∘ k) w) : ZeroFlux xs r k w := by
  have common (U : A → Prop) (hu : Fixed (k ∘ r) U) (eq : U x ↔ U y) :
      total xs (restrict (erased w k) U) = 0 := by
    rw [h.edge all a full f xy ne eq]
    exact prev U ((swap_fixed eq).comp hu)
  intro S hs
  by_cases eq : S x ↔ S y
  · exact common S hs eq
  have apart := cut (fun k => eq (k _ hs))
  let B := Same (Joint r k) x
  have hb : Joint r k B := saturated_joint r k _
  have bx : B x := .refl _ _
  have by' : ¬B y := apart
  have exists_match : ∃ U, Joint r k U ∧ (U x ↔ S x) ∧ (U y ↔ S y) := by
    by_cases hx : S x
    · exact ⟨B,hb,by simp [bx,hx],by
        have hy : ¬ S y := fun a => eq (iff_of_true hx a)
        simp [by',hy]⟩
    · have hy : S y := Classical.byContradiction (fun n => eq (iff_of_false hx n))
      exact ⟨fun i => ¬B i,⟨hb.1.neg,hb.2.neg⟩,by simp [bx,hx],by simp [by',hy]⟩
  obtain ⟨U,hU,l,m⟩ := exists_match
  have st := hU.2.comp hU.1
  have p := common _ (hs.diff st) (by simp [l,m])
  have q := common _ (st.diff hs) (by simp [l,m])
  have u := h.component all a hU
  have t := subtract_sets (erased w k) xs S U
  rw [p,q,u] at t
  omega

/-- Delete any set of edges of a spherical rotation system. The
remaining rotation system is spherical. The flux of every circulation
through the deleted darts in each remaining face is zero. -/
theorem delete_edges (all : Enumeration xs) (ir : Function.Injective r)
    (full : ∀ i, e (e i) = i) (plane : Sphere xs r e)
    {g : A → A} (part : Restriction g e) :
    Sphere xs r g ∧ ∀ w, Circulation xs r e w → ZeroFlux xs r g w := by
  by_cases done : ∀ i, g i = e i
  · have eq : g = e := funext done
    subst g
    refine ⟨plane,?_⟩
    intro w h S _
    refine total_zero ?_
    intro i _
    by_cases f : e i = i
    · have m := h.anti i
      rw [f] at m
      have n : w i = 0 := by omega
      simp [restrict,erased,n]
    · simp [restrict,erased,f]
  obtain ⟨i,a⟩ := Classical.not_forall.mp done
  have f := (part.parts i).resolve_right a
  have ne : i ≠ e i := fun h => a (f.trans h)
  have ig := injective_of_twice part.twice
  let j := swap i (e i) ∘ g
  have drop : rank xs (Fixed j) < rank xs (Fixed g) := by
    have h := (swap_rank all ig i (e i)).2 (fixed_separate ig f ne)
    exact Nat.lt_of_succ_le (Nat.le_of_eq h)
  obtain ⟨hs,flow⟩ := delete_edges all ir full plane (g:=j) (part.insert full f rfl)
  obtain ⟨sphere,sep⟩ := hs.cut all ir ig f ne
  exact ⟨sphere,fun w h => h.remove_one all part full f rfl ne sep (flow w h)⟩
termination_by rank xs (Fixed g)

end
end Negami

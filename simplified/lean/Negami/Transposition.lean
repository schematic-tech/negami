import Negami.Orbits

namespace Negami
set_option autoImplicit false
noncomputable section
open scoped Classical

variable {A : Type} {xs : List A} {x y : A} {p : A → A} {U : A → Prop}

def swap (x y i : A) : A := if i = x then y else if i = y then x else i

@[simp] theorem swap_left (x y : A) : swap x y x = y := by simp [swap]
@[simp] theorem swap_right (x y : A) : swap x y y = x := by
  by_cases h : y = x <;> simp [swap,h]

theorem swap_else {i : A} (a : i ≠ x) (b : i ≠ y) : swap x y i = i := by simp [swap,a,b]

@[simp] theorem swap_twice (x y i : A) : swap x y (swap x y i) = i := by
  by_cases a : i = x
  · simp [a]
  by_cases b : i = y
  · simp [b]
  rw [swap_else a b,swap_else a b]

theorem swap_fixed (h : U x ↔ U y) : Fixed (swap x y) U := by
  intro i
  by_cases a : i = x
  · simpa [a] using h.symm
  by_cases b : i = y
  · simpa [b] using h
  rw [swap_else a b]

theorem Fixed.comp {r : A → A} (a : Fixed p U) (b : Fixed r U) : Fixed (p ∘ r) U :=
  fun i => (a (r i)).trans (b i)

theorem fixed_swap (p : A → A) (x y : A) (h : U x ↔ U y) :
    Fixed (swap x y ∘ p) U ↔ Fixed p U := by
  refine ⟨fun k => ?_,fun k => (swap_fixed h).comp k⟩
  intro i
  exact ((swap_fixed h) (p i)).symm.trans (k i)

theorem tie_fixed (p : A → A) (x y : A) :
    Tie (Fixed (swap x y ∘ p)) x y = Tie (Fixed p) x y := by
  funext u
  exact propext ⟨fun h => ⟨(fixed_swap p x y h.2).mp h.1,h.2⟩,
    fun h => ⟨(fixed_swap p x y h.2).mpr h.1,h.2⟩⟩

-- If only one entry in a list can change, equality of the two
-- totals forces equality at that entry.
theorem single_change {s t : A → Bool} (nd : xs.Nodup) (hx : x ∈ xs)
    (same : ∀ i ∈ xs, i ≠ x → s i = t i) (total : xs.countP s = xs.countP t) :
    s x = t x := by
  obtain ⟨a,b,rfl⟩ := List.append_of_mem hx
  have perm : (a ++ x::b).Perm (x::(a++b)) := List.perm_middle
  rw [perm.countP_eq,perm.countP_eq,List.countP_cons,List.countP_cons] at total
  have abs := (List.nodup_cons.mp (nd.perm perm)).1
  have e : (a ++ b).countP s = (a ++ b).countP t :=
    List.countP_congr fun i hi => by
      rw [same i (perm.mem_iff.mpr (List.mem_cons_of_mem _ hi)) (fun e => abs (e ▸ hi))]
  rw [e] at total
  cases u : s x <;> cases v : t x <;> simp [u,v] at total ⊢

-- Joining two cycles at x and y puts both letters on the same cycle.
theorem joined (e : Enumeration xs) (inj : Function.Injective p)
    (cut : ¬Same (Fixed p) x y) : Same (Fixed (swap x y ∘ p)) x y := by
  obtain ⟨fs,prm,cycles,_⟩ := e.orbits inj
  obtain ⟨l,hl,hx⟩ := List.mem_flatten.mp (prm.mem_iff.mpr (e.complete x))
  have nd := (List.pairwise_flatten.mp (e.nd.perm prm.symm)).1 _ hl
  have other : y ∉ l := fun hy => cut ((cycles _ hl).together hx hy)
  intro u h
  let s (i : A) := decide (u i)
  let t (i : A) := s (swap x y i)
  have eq : l.countP s = l.countP t := by
    rw [← ((cycles _ hl).perm inj nd).countP_eq t,List.countP_map]
    exact List.countP_congr fun i _ => by simpa [s,t] using (h i).symm
  have same (i : A) (hi : i ∈ l) (k : i ≠ x) : s i = t i := by
    unfold t
    rw [swap_else (y:=y) k (fun m => other (m ▸ hi))]
  have z := single_change nd hx same eq
  simpa [s,t] using Bool.eq_iff_iff.mp z

theorem swap_rank (e : Enumeration xs) (inj : Function.Injective p)
    (x y : A) :
    let a := rank xs (Fixed p)
    let b := rank xs (Fixed (swap x y ∘ p))
    b ≤ a + 1 ∧ (¬Same (Fixed p) x y → b + 1 = a) := by
  have h := congrArg (rank xs) (tie_fixed p x y)
  have m : rank xs (Fixed (swap x y ∘ p)) ≤ rank xs (Fixed p) + 1 := by
    have t := rank_le (P:=Tie (Fixed p) x y) (Q:=Fixed p) e (fun _ w => w.1)
    by_cases k : Same (Fixed (swap x y ∘ p)) x y
    · rw [tie_same k] at h
      omega
    have n := separate_rank e (saturated_fixed _) k
    omega
  refine ⟨m,fun cut => ?_⟩
  rw [tie_same (joined e inj cut)] at h
  rw [h]
  exact separate_rank e (saturated_fixed _) cut

end
end Negami

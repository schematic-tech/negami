import Negami.Transposition

namespace Negami
set_option autoImplicit false
noncomputable section
open scoped Classical

variable {A : Type} {xs : List A} {x y : A} {r e : A → A}

theorem rank_bound (l : List A) (h : Enumeration l) (P : Family A) :
    rank l P ≤ l.length := nodup_le (h.reps P).nodup (fun _ _ => h.complete _)

theorem rank_id (h : Enumeration xs) : rank xs (Fixed id) = xs.length :=
  (show Representatives (Fixed id) xs from
    ⟨h.nd, fun i _ _ _ eq => ((eq (i = ·) (fun _ => Iff.rfl)).mp rfl),
      fun i => ⟨i,h.complete i,Same.refl _ i⟩⟩).size h

theorem joint_id (r : A → A) : Joint r id = Fixed r := by
  funext u
  exact propext ⟨And.left,fun a => ⟨a,fun _ => Iff.rfl⟩⟩

theorem fixed_separate (inj : Function.Injective e) (f : e x = x)
    (ne : x ≠ y) : ¬Same (Fixed e) x y := by
  intro k
  have c : Fixed e (x = ·) :=
    fun i => ⟨fun h => inj (f.trans h),fun h => by rw [← h,f]⟩
  exact ne ((k _ c).mp rfl)

theorem join_components (r : A → A) (n : e x = x) (y : A) :
    Joint r (swap x y ∘ e) = Tie (Joint r e) x y := by
  funext u
  apply propext
  constructor
  · intro h
    have w := h.2 x
    rw [Function.comp_apply,n,swap_left] at w
    exact ⟨⟨h.1,(fixed_swap _ _ _ w.symm).mp h.2⟩,w.symm⟩
  · intro h
    exact ⟨h.1.1,(fixed_swap _ _ _ h.2).mpr h.1.2⟩

theorem inj_swap (i : Function.Injective e) (x y : A) :
    Function.Injective (swap x y ∘ e) := by
  intro a b h
  exact i (by simpa [Function.comp_def] using congrArg (swap x y) h)

theorem swap_unwind (e : A → A) (x y : A) : swap x y ∘ (swap x y ∘ e) = e :=
  funext fun _ => swap_twice _ _ _

-- These counts also allow inactive edge ends, which are fixed by e.
-- In that case #edges is #darts minus the number of orbits of e.
def Sphere (xs : List A) (r e : A → A) :=
  rank xs (Fixed r) + rank xs (Fixed e) + rank xs (Fixed (e ∘ r)) =
    xs.length + 2 * rank xs (Joint r e)

def deficit (xs : List A) (r e : A → A) : Int :=
  (xs.length : Int) + 2 * rank xs (Joint r e) -
    (rank xs (Fixed r) + rank xs (Fixed e) + rank xs (Fixed (e ∘ r)))

theorem sphere_zero : Sphere xs r e ↔ deficit xs r e = 0 := by
  unfold Sphere deficit
  omega

theorem inserting (all : Enumeration xs) (ir : Function.Injective r) (ie : Function.Injective e)
    (x y : A) (f : e x = x) (n : x ≠ y) :
    let j := swap x y ∘ e
    deficit xs r e ≤ deficit xs r j ∧
    (deficit xs r e = deficit xs r j → ¬ Same (Fixed (e ∘ r)) x y → ¬ Same (Joint r e) x y) := by
  have gain := (swap_rank all ie x y).2 (fixed_separate ie f n)
  have k := swap_rank all (p:=e ∘ r) (fun _ _ a => ir (ie a)) x y
  have l := k.1
  have eq : (swap x y ∘ e) ∘ r = swap x y ∘ (e ∘ r) := rfl
  dsimp only
  unfold deficit
  rw [join_components r f,eq]
  by_cases t : Same (Joint r e) x y
  · rw [tie_same t]
    refine ⟨by omega, fun h cut => ?_⟩
    have := k.2 cut
    omega
  · have cut : ¬Same (Fixed (e ∘ r)) x y :=
      fun h => t (h.weaken fun _ w => w.2.comp w.1)
    have := k.2 cut
    have s := separate_rank all (saturated_joint r e) t
    exact ⟨by omega,fun _ _ => t⟩

theorem euler_upper (all : Enumeration xs) (ir : Function.Injective r)
    {p : A → A} (ip : Function.Injective p) : 0 ≤ deficit xs r p := by
  by_cases trivial : ∀ i, i = p i
  · have eq : p = id := funext fun i => (trivial i).symm
    rw [eq,deficit,rank_id all,joint_id,Function.id_comp]
    omega
  obtain ⟨i,ne⟩ := Classical.not_forall.mp trivial
  let q := swap i (p i) ∘ p
  have h : q i = i := swap_right _ _
  have ij : Function.Injective q := inj_swap ip _ _
  have e : swap i (p i) ∘ q = p := swap_unwind _ _ _
  have k := (swap_rank all ij i (p i)).2 (fixed_separate ij h ne)
  rw [e] at k
  have dec : xs.length - rank xs (Fixed q) < xs.length - rank xs (Fixed p) := by
    have := rank_bound xs all (Fixed q)
    omega
  have prev := euler_upper all ir ij
  have j := (inserting all ir ij i _ h ne).1
  rw [e] at j
  exact Int.le_trans prev j
termination_by xs.length - rank xs (Fixed p)

theorem Sphere.cut (s : Sphere xs r (swap x y ∘ e))
    (all : Enumeration xs) (ir : Function.Injective r) (ie : Function.Injective e)
    (f : e x = x) (n : x ≠ y) :
    Sphere xs r e ∧ (¬Same (Fixed (e ∘ r)) x y → ¬Same (Joint r e) x y) := by
  obtain ⟨a,b⟩ := inserting all ir ie x y f n
  have h := sphere_zero.mp s
  have k := euler_upper all ir ie
  have z : deficit xs r e = 0 := by omega
  exact ⟨sphere_zero.mpr z,b (z.trans h.symm)⟩

end
end Negami

import Negami.Vertices
import Negami.Euler

namespace Negami.Rim
set_option autoImplicit false
noncomputable section
open scoped Classical

variable {A : Type} (Q : Rim A)

def points (d : A) :=
  (if Q.C d then 1 else 0) + (if Q.M d then 1 else 0) +
    (if Q.E d then 1 else 0) + (if Q.T d then 2 else 0)

-- Per original vertex, one point for each port of the cubic
-- system and two per triangular corner, gives exactly six.
theorem six (d : A) :
    Q.points d + Q.points (Q.r d) + Q.points (Q.h d) + Q.points (Q.l d) = 6 := by
  have k : Q.C (Q.r d) ↔ Q.C (Q.l d) := (Q.chosen_h (Q.r d)).symm
  simp only [points,k,chosen_h,M,E,S,lr,rr,hr,lh,rh,hh,ll,rl,hl]
  by_cases z : Q.T d ∨ Q.T (Q.r d) ∨ Q.T (Q.h d) ∨ Q.T (Q.l d)
  · have no (a : Q.T d) (b : Q.T (Q.r d)) (c : Q.T (Q.h d)) (e : Q.T (Q.l d)) :
        False := Q.not_full ⟨a,e⟩ b c
    simp only [C,ll,rl,hl,bent_l]
    by_cases a : Q.T d <;> by_cases b : Q.T (Q.r d) <;>
      by_cases c : Q.T (Q.h d) <;> by_cases e : Q.T (Q.l d) <;>
      first | exact False.elim (no a b c e) | simp [a,b,c,e] at z ⊢
  · simp only [not_or] at z
    obtain ⟨a,b,c,e⟩ := z
    rcases Q.m_cases (d:=d) ⟨a,e⟩ with u|u|u
    · simp [a,b,c,e,u.1,show ¬Q.C (Q.l d) from Q.pair_exclusive u.1]
    · simp [a,b,c,e,u.1,show ¬Q.C d from fun h => Q.pair_exclusive h u.1]
    · exact False.elim (c u.1.1)

theorem all_six (l : List A) :
    bill Q.points l + bill Q.points (l.map Q.r) + bill Q.points (l.map Q.h) +
      bill Q.points (l.map Q.l) = 6*l.length := by
  induction l with
  | nil => rfl
  | cons d v ih =>
    have := Q.six d
    simp only [bill,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

def count (l : List A) (p : A → Prop) := l.countP fun i => decide (p i)

theorem points_sum (l : List A) : bill Q.points l =
    count l Q.C + count l Q.M + count l Q.E + 2 * count l Q.T := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [bill,List.map_cons,List.sum_cons,count,List.countP_cons,decide_eq_true_iff] at *
    unfold points at *
    split <;> split <;> split <;> split <;> omega

def exterior := Q.faces.filter fun l => l.length != 3

theorem in_exterior {u : List A} :
    u ∈ Q.exterior ↔ u ∈ Q.faces ∧ u.length ≠ 3 := by simp [exterior]

theorem tri_count (ls : List (List A)) (ok : ∀ l ∈ ls, l ∈ Q.faces) :
    count ls.flatten Q.T + 3 * (ls.filter fun l => l.length != 3).length = 3 * ls.length := by
  induction ls with
  | nil => rfl
  | cons y ys ih =>
    have hy := ok y (by simp)
    have s := ih (fun i hi => ok i (List.mem_cons_of_mem _ hi))
    simp only [count,List.flatten_cons,List.countP_append,List.length_cons] at s ⊢
    by_cases h : y.length = 3
    · have all : (y.countP fun i => decide (Q.T i)) = y.length :=
        List.countP_eq_length.mpr fun i hi => decide_eq_true ((Q.triangle_size hy hi).mpr h)
      simp [h,all] at s ⊢
      omega
    · have none : (y.countP fun i => decide (Q.T i)) = 0 :=
        List.countP_eq_zero.mpr fun i hi k => h
          ((Q.triangle_size hy hi).mp (of_decide_eq_true k))
      simp [h,none] at s ⊢
      omega

theorem pins_list : ∃ ps : List Q.Pin, Enumeration ps ∧
    ps.length = count Q.darts Q.C + count Q.darts Q.M + count Q.darts Q.E := by
  obtain ⟨s,hs,ns⟩ := Q.finite.select Q.C
  obtain ⟨m,hm,nm⟩ := Q.finite.select Q.M
  obtain ⟨p,hp,np⟩ := Q.finite.select Q.E
  let x (a : {d // Q.C d}) : Q.Pin := .short a.val a.property
  let y (a : {d // Q.M d}) : Q.Pin := .edge a.val a.property
  let z (a : Q.End) : Q.Pin := .path a
  have sx : Function.Injective x := fun a b h => Subtype.ext (by simpa [x] using h)
  have sy : Function.Injective y := fun a b h => Subtype.ext (by simpa [y] using h)
  have sz : Function.Injective z := fun a b h => by simpa [z] using h
  refine ⟨s.map x ++ m.map y ++ p.map z,⟨?_,?_⟩,?_⟩
  · simp only [List.nodup_append,nodup_map hs.nd sx,nodup_map hm.nd sy,nodup_map hp.nd sz,
      true_and,List.mem_map,List.mem_append]
    simp [x,y,z]
    grind
  · intro i
    simp only [List.mem_append,List.mem_map]
    cases i with
    | short a w => exact .inl (.inl ⟨⟨a,w⟩,hs.complete _,rfl⟩)
    | edge a w => exact .inl (.inr ⟨⟨a,w⟩,hm.complete _,rfl⟩)
    | path a => exact .inr ⟨a,hp.complete _,rfl⟩
  · rw [List.length_append,List.length_append,List.length_map,List.length_map,List.length_map]
    rw [ns (fun i => decide (Q.C i)) (by simp),nm (fun i => decide (Q.M i)) (by simp),
      np (fun i => decide (Q.E i)) (by simp)]
    rfl

theorem budget : ∃ ps : List Q.Pin, Enumeration ps ∧
    ps.length + 12 ≤ 6 * Q.exterior.length := by
  obtain ⟨ps,all,n⟩ := Q.pins_list
  have p := Q.all_six Q.faces.flatten
  rw [bill_perm (Q.finite.perm Q.inj_r),bill_perm (Q.finite.perm Q.inj_h),
    bill_perm (Q.finite.perm Q.inj_l),points_sum] at p
  have s := Q.sphere
  have k := Q.tri_count Q.faces (fun _ h => h)
  unfold darts at n
  refine ⟨ps,all,?_⟩
  unfold exterior
  omega

end
end Negami.Rim

import Negami.Tips

namespace Negami
set_option autoImplicit false

-- The three families of link symbols. A path carries the orientation
-- of each endpoint's star, viewed from the specified side.
def shortLink (x z : Port) (bend dot : Bool) : Link :=
  ⟨x,z,2*bend.toNat + dot.toNat,0,0⟩

def mPort (x : Nat) := if x = 0 then Port.m else Port.e

def mLink (x y : Nat) (sw : Bool) : Link := ⟨mPort x, mPort y,sw.toNat,x,y⟩

def pPort (orient side : Bool) := if orient = side then Port.p else Port.q

def pathLink (x y : Bool) (n : Nat) (side : Bool) : Link :=
  ⟨pPort x side,pPort y (!side),keep n,0,0⟩

theorem short_mem {x z : Port} (h : x ∈ [Port.y,.l,.d]) (k : z ∈ [Port.y,.l,.d])
    {a b : Bool} (good : (x ≠ .d ∨ z ≠ .d) ∧ (b.toNat = 0 ∨ (x ≠ .d ∧ z ≠ .d))) :
    shortLink x z a b ∈ rawLinks := by
  simp only [rawLinks,List.mem_mergeSort,List.mem_append]
  refine .inl (.inl (List.mem_flatMap.mpr ⟨x,h,List.mem_flatMap.mpr ⟨z,k,
    List.mem_flatMap.mpr ⟨a.toNat,by cases a <;> simp,
      List.mem_filterMap.mpr ⟨b.toNat,by cases b <;> simp,?_⟩⟩⟩⟩))
  rw [ite_eq_left good]
  rfl

theorem m_mem {x y : Nat} (a : x ≤ 2) (b : y ≤ 2) (sw : Bool) :
    mLink x y sw ∈ rawLinks := by
  have le (i : Nat) (h : i ≤ 2) : i ∈ [0,1,2] := by simp;omega
  simp only [rawLinks,List.mem_mergeSort,List.mem_append]
  exact .inl (.inr (List.mem_flatMap.mpr ⟨x,le _ a,List.mem_flatMap.mpr
    ⟨y,le _ b,List.mem_map.mpr ⟨sw.toNat,by cases sw <;> simp,rfl⟩⟩⟩))

theorem p_mem (x y : Bool) (n : Nat) (b : Bool) : pathLink x y n b ∈ rawLinks := by
  have mem (a c : Bool) : pPort a c ∈ [Port.p,.q] := by unfold pPort;split <;> simp
  simp only [rawLinks,List.mem_mergeSort,List.mem_append]
  exact .inr (List.mem_flatMap.mpr ⟨_,mem x b,List.mem_flatMap.mpr ⟨_,mem y (!b),
    List.mem_map.mpr ⟨keep n,List.mem_range.mpr (Nat.lt_succ_of_le (decomposition n).2.1),rfl⟩⟩⟩)

theorem path_ok (x y : Bool) (n : Nat) (b : Bool) :
    Admissible (pathLink x y n b) (removed n) := by
  rcases (decomposition n).2.2 with h|h
  · exact .inl h
  exact .inr ⟨by cases x <;> cases b <;> rfl,h⟩

namespace Rim
noncomputable section
open scoped Classical
variable {A : Type} (Q : Rim A)

inductive Pin : Type where
| short (c : A) (chosen : Q.C c)
| edge (d : A) (ordinary : Q.M d)
| path (s : Q.End)

def opp : Q.Pin → Q.Pin
| .short c h => .short (Q.h c) ((Q.chosen_h _).mpr h)
| .edge d w => .edge (Q.e d) ((Q.ordinary_e _).mpr w)
| .path s => .path (Q.far s)

@[simp] theorem opp_twice (i : Q.Pin) : Q.opp (Q.opp i) = i := by
  cases i <;> simp [opp]

def groups : Q.Pin → Nat
| .path s => removed (Q.length s)
| _ => 0

def shortPort (c : A) : Port :=
  if Q.T c then .y else if Q.dot c then .d else .l

def mark (d : A) (side : Bool) :=
  if Q.E (Q.h d) then 1 + (if side then Q.dot (Q.l d) else Q.dot d).toNat else 0

def raw : Q.Pin → Bool → Link
| .short c _,side => shortLink (Q.shortPort c) (Q.shortPort (Q.h c))
    (Q.bent (Q.r c)) (if side then Q.dot (Q.r c) else Q.dot (Q.l c))
| .edge d _,side => mLink (Q.mark d side) (Q.mark (Q.e d) (!side)) (Q.change d)
| .path s,side => pathLink (Q.forward s) (Q.forward (Q.far s)) (Q.length s) side

theorem short_type (c : A) : Q.shortPort c ∈ [Port.y,.l,.d] := by
  unfold shortPort
  split
  · simp
  split <;> simp

theorem d_port (c : A) : Q.shortPort c = .d ↔ Q.dot c = true := by
  unfold shortPort
  split
  · rename_i h
    simp [Q.no_dot h]
  split <;> simp_all

theorem mark_bound (d : A) (b : Bool) : Q.mark d b ≤ 2 := by
  unfold mark
  split
  · have := Bool.toNat_le (if b then Q.dot (Q.l d) else Q.dot d)
    omega
  exact Nat.zero_le _

theorem valid_raw (i : Q.Pin) (b : Bool) : Q.raw i b ∈ rawLinks := by
  cases i with
  | short c w =>
    apply short_mem (Q.short_type c) (Q.short_type (Q.h c))
    have one := Q.one_dot c
    simp only [ne_eq,Q.d_port]
    have h (x : Bool) : x = true ↔ x.toNat = 1 := Bool.toNat_eq_one.symm
    rw [h,h]
    cases b <;> simp only [Bool.false_eq_true,↓reduceIte] <;> omega
  | edge d w => exact m_mem (Q.mark_bound _ _) (Q.mark_bound _ _) _
  | path s => exact p_mem _ _ _ _

theorem raw_reverse (i : Q.Pin) (b : Bool) :
    Q.raw (Q.opp i) (!b) = (Q.raw i b).reverse := by
  cases i with
  | short c w => cases b <;> simp [opp,raw,Link.reverse,shortLink]
  | edge d w => simp [opp,raw,Link.reverse,mLink]
  | path s => simp [opp,raw,Link.reverse,pathLink]

theorem mark_flip (d : A) (b : Bool) :
    Q.mark d (!b) = if Q.mark d b = 0 then 0 else 3 - Q.mark d b := by
  unfold mark
  split
  · rename_i h
    have s := Q.end_dot h
    rw [rh,hh] at s
    cases b <;> simp <;> omega
  · rfl

theorem short_other (d : A) (chosen : Q.C d) (b : Bool) :
    Q.raw (.short d chosen) (!b) = (Q.raw (.short d chosen) b).other := by
  have good := Q.one_dot d
  have small (k : Port) (h : k ∈ [Port.y,.l,.d]) :
      (k == .p || k == .q) = false ∧ (k == .m || k == .e) = false := by
    simp at h
    rcases h with rfl|rfl|rfl <;> decide
  have a := small (Q.shortPort d) (Q.short_type _)
  simp only [raw,Link.other,Link.path,Link.ordinary,shortLink,a.1,a.2,
    Bool.false_eq_true,↓reduceIte,Bool.or_eq_true,beq_iff_eq,Q.d_port]
  by_cases h : Q.dot d = true ∨ Q.dot (Q.h d) = true
  · rw [ite_eq_left h]
    have p : Q.dot (Q.r d) = false ∧ Q.dot (Q.l d) = false := by
      rw [← Bool.toNat_eq_zero,← Bool.toNat_eq_zero]
      rcases h with t|t <;> simp [t] at good <;> omega
    simp [p]
  · simp only [h,↓reduceIte]
    simp only [Bool.eq_false_iff.mpr (fun t => h (.inl t)),
      Bool.eq_false_iff.mpr (fun t => h (.inr t))] at good
    cases hr : Q.dot (Q.r d) <;> cases hl : Q.dot (Q.l d) <;>
      simp [hr,hl] at good <;> first | contradiction | cases b <;> cases Q.bent (Q.r d) <;> rfl

theorem raw_other (i : Q.Pin) (b : Bool) :
    Q.raw i (!b) = (Q.raw i b).other := by
  cases i with
  | short c h => exact Q.short_other c h b
  | edge d h =>
    have k (x : Nat) : (mLink x (Q.mark (Q.e d) (!b)) (Q.change d)).path = false ∧
        (mLink x (Q.mark (Q.e d) (!b)) (Q.change d)).ordinary = true := by
      unfold mLink Link.path Link.ordinary mPort
      split <;> exact ⟨rfl,rfl⟩
    simp only [raw,Link.other,(k _).1,(k _).2,Bool.false_eq_true,↓reduceIte]
    simp only [mLink]
    have port (a : A) (t : Bool) : mPort (Q.mark a (!t)) = mPort (Q.mark a t) := by
      simp only [mPort,mark]
      split <;> simp
    rw [port,port,Q.mark_flip d b,Q.mark_flip (Q.e d) (!b)]
    simp only [beq_iff_eq]
  | path s =>
    simp only [raw]
    generalize Q.forward s = u
    generalize Q.forward (Q.far s) = v
    cases u <;> cases v <;> cases b <;> rfl

theorem groups_ok (i : Q.Pin) : Admissible (Q.raw i true) (Q.groups i) := by
  cases i with
  | short | edge => exact .inl rfl
  | path => exact path_ok _ _ _ _

end
end Rim
end Negami

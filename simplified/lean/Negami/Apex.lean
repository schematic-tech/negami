import Negami.Cover

namespace Negami
set_option autoImplicit false

/-- Labels 0,...,5 occur in consecutive pairs. Label 6 is alone in
its part. This is exactly the adjacency rule for K_{1,2,2,2}. -/
def K (i j : Nat) : Prop := i < 7 ∧ j < 7 ∧ i/2 ≠ j/2

def nearby (i : Nat) := (List.range 7).filter fun j => i/2 != j/2

theorem nearby_mem {i : Nat} (small : i < 7) (j : Nat) :
    j ∈ nearby i ↔ K i j := by simp [nearby,K,small]

theorem nearby_len {i : Nat} (small : i < 6) : (nearby i).length = 5 := by
  have k : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

def unitAt (a b : Nat) (i j : Nat) : Int := if i = a ∧ j = b then 1 else 0

-- Give a unit flow to the directed triangle i → 6 → j → i.
def current (i j a b : Nat) : Int :=
  unitAt i 6 a b - unitAt i 6 b a + (unitAt 6 j a b - unitAt 6 j b a) +
    (unitAt j i a b - unitAt j i b a)

theorem unit_sum (a : Nat) {l : List Nat} (n : l.Nodup) :
    total l (fun k => if k=a then (1:Int) else 0) = if a ∈ l then 1 else 0 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    obtain ⟨left,r⟩ := List.nodup_cons.mp n
    by_cases h : b = a
    · subst b
      simp [ih r,left]
    · simp [ih r,h,Ne.symm h]

theorem arrow_sum {a b : Nat} (edge : K a b)
    (v : Nat) {l : List Nat} (n : l.Nodup) (cover : ∀ i, i ∈ l ↔ K v i) :
    total l (fun i => unitAt a b v i - unitAt a b i v) =
      (if v=a then 1 else 0) - (if v=b then 1 else 0) := by
  rw [total_sub]
  have dist : a ≠ b := fun e => edge.2.2 (by rw [e])
  by_cases u : v = a
  · subst v
    have q := (cover b).mpr edge
    have z : total l (fun i => unitAt a b i a) = 0 := total_zero (fun i _ => by simp [unitAt,dist])
    rw [z]
    have eq : unitAt a b a = fun i => if i=b then 1 else 0 := by funext i;simp [unitAt]
    simp [eq,dist,q,unit_sum b n]
  by_cases h : v = b
  · subst v
    have t : K b a := ⟨edge.2.1,edge.1,Ne.symm edge.2.2⟩
    have q := (cover a).mpr t
    have z : total l (fun i => unitAt a b b i) = 0 :=
      total_zero (fun i _ => by simp [unitAt,u])
    rw [z]
    simp [unitAt,u,unit_sum a n,q]
  rw [total_zero (u:=fun i => unitAt a b v i) (fun _ _ => by simp [unitAt,u]),
    total_zero (u:=fun i => unitAt a b i v) (fun _ _ => by simp [unitAt,h])]
  simp [u,h]

theorem conservation {i j : Nat} (hi : i < 6) (hj : j < 6) (diff : i/2 ≠ j/2)
    (v : Nat) (l : List Nat) (n : l.Nodup) (cover : ∀ b, b ∈ l ↔ K v b) :
    total l (current i j v) = 0 := by
  have a : K i 6 := by unfold K;omega
  have b : K 6 j := by unfold K;omega
  have c : K j i := by unfold K;omega
  unfold current
  rw [total_add,total_add,arrow_sum a v n cover,arrow_sum b v n cover,arrow_sum c v n cover]
  omega

theorem current_spoke {i j a : Nat} (hi : i < 6) (hj : j < 6) (ha : a < 6) :
    current i j a 6 = (if a=i then 1 else 0) - (if a=j then 1 else 0) := by
  have x : 6 ≠ i := by omega
  have y : 6 ≠ j := by omega
  have z : a ≠ 6 := by omega
  simp [current,unitAt,x,y,z]
  omega

abbrev Apex (A : Type) := Cover K A

namespace Apex
variable {A : Type} (G : Apex A)

theorem flow {i j : Nat} (hi : i < 6) (hj : j < 6) (diff : i/2 ≠ j/2) :
    Circulation G.darts G.r G.e (fun d => current i j (G.lab d) (G.nbr d)) :=
  G.pullback _ (by intro a b _;unfold current;omega) (conservation hi hj diff)

theorem small (d : A) : G.lab d < 7 := (G.edge d).1
theorem parts (d : A) : G.lab d / 2 ≠ G.nbr d / 2 := (G.edge d).2.2

theorem around {d : A} (hd : G.lab d < 6) :
    ∃ t, Along G.r d (d::t) d ∧ (d::t).Nodup ∧ t.length = 4 ∧
      6 ∈ (d::t).map G.nbr ∧ ((d::t).map G.nbr).Nodup := by
  obtain ⟨l,p,n,k⟩ := G.orbit d
  obtain ⟨t,prm,w⟩ := p.rotate k
  have nd := n.perm prm.symm
  have h := G.neighbours (l:=d::t) ⟨by simp,⟨d,w⟩⟩ nd (d:=d) (by simp)
  have eq : ((d::t).map G.nbr).Perm (nearby (G.lab d)) :=
    perm_of_nodup h.1 (List.Pairwise.filter _ List.nodup_range)
      (fun i => (h.2 i).trans (nearby_mem (G.small d) i).symm)
  have size := eq.length_eq
  rw [List.length_map,List.length_cons,nearby_len hd] at size
  exact ⟨t,w,nd,by omega,(h.2 _).mpr (by unfold K;omega),h.1⟩

theorem cycle_five {d : A} (hd : G.lab d < 6) :
    G.r (G.r (G.r (G.r (G.r d)))) = d ∧
    [d,G.r d,G.r (G.r d),G.r (G.r (G.r d)),G.r (G.r (G.r (G.r d)))].Nodup ∧
    6 ∈ [G.nbr d,G.nbr (G.r d),G.nbr (G.r (G.r d)),G.nbr (G.r (G.r (G.r d))),
      G.nbr (G.r (G.r (G.r (G.r d))))] ∧
    [G.nbr d,G.nbr (G.r d),G.nbr (G.r (G.r d)),G.nbr (G.r (G.r (G.r d))),
      G.nbr (G.r (G.r (G.r (G.r d))))].Nodup := by
  obtain ⟨t,w,n,h,k,p⟩ := G.around hd
  cases t with
  | nil => simp at h
  | cons a t =>
    cases t with
    | nil => simp at h
    | cons b t =>
      cases t with
      | nil => simp at h
      | cons c t =>
        cases t with
        | nil => simp at h
        | cons m t =>
          simp at h
          subst t
          cases w with
          | cons u => cases u with
            | cons u => cases u with
              | cons u => cases u with
                | cons u => cases u with
                  | cons z => exact ⟨z.empty,n,k,p⟩

end Apex
end Negami

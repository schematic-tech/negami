import Negami.RimEuler

namespace Negami
set_option autoImplicit false
noncomputable section
open scoped Classical
variable {A : Type}

theorem total_list {l t : List A} (e : Enumeration l) (nd : t.Nodup) (w : A → Int) :
    total l (restrict w (fun i => i ∈ t)) = total t w := by
  obtain ⟨r,p⟩ := perm_rest nd (m:=l) (fun i _ => e.complete i)
  have h := (List.nodup_append.mp (e.nd.perm p)).2.2
  rw [total_perm p,total_append]
  have a : total t (restrict w (fun i => i ∈ t)) = total t w :=
    total_congr fun i hi => by simp [restrict,hi]
  have b : total r (restrict w (fun i => i ∈ t)) = 0 :=
    total_zero fun i hi => by
      have no : i ∉ t := fun u => h _ u _ hi rfl
      simp [restrict,no]
  omega

namespace Apex
variable (G : Apex A)

-- Put the inactive spoke end back into the rim walk at each dot.
def insert (d : G.Dart) :=
  if G.dot d then [d.val,G.r d.val] else [d.val]

theorem at_dot {d : G.Dart} (hd : G.dot d = true) :
    G.nbr (G.r d.val) = 6 ∧ ¬G.live (G.r d.val) := by
  have eq := of_decide_eq_true hd
  exact ⟨eq,fun a => (Nat.ne_of_lt a.2) eq⟩

theorem returns (d : G.Dart) :
    Along (G.cut ∘ G.r) d.val (G.insert d) (G.step d).val := by
  rw [G.next_face,insert,skip]
  cases h : G.dot d
  · have n : G.nbr (G.r d.val) ≠ 6 := by simpa [dot] using h
    rw [ite_eq_right n]
    exact .cons (.nil _)
  obtain ⟨a,b⟩ := G.at_dot h
  rw [ite_eq_left a]
  apply Along.cons
  have eq : (G.cut ∘ G.r) d.val = G.r d.val := by simp [cut,b]
  rw [eq]
  exact .cons (.nil _)

theorem insert_walk {d j : G.Dart} {l : List G.Dart} (p : Along G.step d l j) :
    Along (G.cut ∘ G.r) d.val (l.flatMap G.insert) j.val := by
  induction p with
  | nil => exact .nil _
  | cons _ ih => exact (G.returns _).append ih

theorem insert_disjoint {d i : G.Dart} (ne : d ≠ i)
    (j : A) (hj : j ∈ G.insert d) (k : A) (hk : k ∈ G.insert i) : j ≠ k := by
  have either (v : G.Dart) (x : A) (h : x ∈ G.insert v) :
      x = v.val ∨ (x = G.r v.val ∧ ¬ G.live x) := by
    cases t : G.dot v
    · exact .inl (by simpa [insert,t] using h)
    have a : x = v.val ∨ x = G.r v.val := by simpa [insert,t] using h
    rcases a with rfl|rfl
    · exact .inl rfl
    exact .inr ⟨rfl,(G.at_dot t).2⟩
  intro eq
  subst k
  rcases either d j hj with u|⟨u,f⟩ <;> rcases either i j hk with v|⟨v,g⟩
  · exact ne (Subtype.ext (u.symm.trans v))
  · exact g (u.symm ▸ d.property)
  · exact f (v.symm ▸ i.property)
  · exact ne (Subtype.ext (Cover.rot G (u.symm.trans v)))

theorem insert_simple {l : List G.Dart} (h : l.Nodup) : (l.flatMap G.insert).Nodup := by
  refine List.pairwise_flatMap.mpr ⟨?_,List.Pairwise.imp (fun n => G.insert_disjoint n) h⟩
  intro d _
  cases t : G.dot d
  · simp [insert,t]
  have ne : d.val ≠ G.r d.val := fun eq => (G.at_dot t).2 (eq ▸ d.property)
  simp [insert,t,ne]

theorem insert_cycle {l : List G.Dart} (p : Circuit G.step l) :
    Circuit (G.cut ∘ G.r) (l.flatMap G.insert) := by
  obtain ⟨d,h⟩ := p.closed
  refine ⟨?_,⟨_,G.insert_walk h⟩⟩
  cases l with
  | nil => exact False.elim (p.ne rfl)
  | cons d l =>
    rw [List.flatMap_cons]
    exact fun eq => by
      have u := (List.append_eq_nil_iff.mp eq).1
      unfold insert at u
      split at u <;> contradiction

def weight (i j : Nat) (d : A) := current i j (G.lab d) (G.nbr d)

def count (l : List G.Dart) (i : Nat) :=
  l.countP fun d => G.dot d && G.label d == i

theorem one_position {i j : Nat} (hi : i<6) (hj : j<6) (d : G.Dart) :
    total (G.insert d) (erased (G.weight i j) G.cut) =
       (if G.dot d && G.label d == i then 1 else 0) -
       (if G.dot d && G.label d == j then 1 else 0) := by
  have h : G.cut d.val ≠ d.val := by simp [cut,d.property,G.distinct]
  cases t : G.dot d
  · simp [insert,t,erased,h]
  have q : G.cut (G.r d.val) = G.r d.val := by simp [cut,(G.at_dot t).2]
  simp [insert,t,erased,h,q,weight,(G.at_dot t).1,current_spoke hi hj d.property.1,label]

theorem all_positions {i j : Nat} (hi : i<6) (hj : j<6) (l : List G.Dart) :
    total (l.flatMap G.insert) (erased (G.weight i j) G.cut) =
      (G.count l i : Int) - G.count l j := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    rw [List.flatMap_cons,total_append,G.one_position hi hj,ih]
    simp only [count,List.countP_cons]
    split <;> split <;> omega

theorem adjacent_counts {l : List G.Dart} (p : Circuit G.step l) (n : l.Nodup)
    {i j : Nat} (hi : i < 6) (hj : j < 6) (diff : i/2 ≠ j/2) :
    G.count l i = G.count l j := by
  have frozen := (G.insert_cycle p).fixed
    (fun _ _ h => Cover.rot G (injective_of_twice G.cut_edges.twice h)) (G.insert_simple n)
  have zero := G.rest.2 (G.weight i j) (G.flow hi hj diff) _ frozen
  rw [total_list G.finite (G.insert_simple n),G.all_positions hi hj] at zero
  omega

theorem balanced {l : List G.Dart} (p : Circuit G.step l) (n : l.Nodup)
    {i j : Nat} (hi : i < 6) (hj : j < 6) : G.count l i = G.count l j := by
  by_cases h : i/2 = j/2
  · let m := if i/2 = 0 then 2 else 0
    have k : m < 6 := by unfold m; split <;> omega
    have a : i/2 ≠ m/2 := by unfold m; split <;> omega
    exact (G.adjacent_counts p n hi k a).trans
      (G.adjacent_counts p n k hj (by omega))
  exact G.adjacent_counts p n hi hj h

end Apex
end
end Negami

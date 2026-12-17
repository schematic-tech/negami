import Negami.RimDarts

namespace Negami
set_option autoImplicit false
noncomputable section
open scoped Classical
variable {A B : Type} {l : List A} {P : Family A}

theorem cover_rank (e : Enumeration l) {xs : List A}
    (cover : ∀ i, ∃ j ∈ xs, Same P i j) : rank l P ≤ xs.length := by
  let rep (x : A) := (cover x).choose
  have h (x : A) : Same P x (rep x) := (cover x).choose_spec.2
  let t := representatives P l
  have p := e.reps P
  have nd : (t.map rep).Nodup := by
    refine List.pairwise_map.mpr (List.Pairwise.imp_of_mem ?_ p.nodup)
    intro i j hi hj neq eq
    apply neq
    have w := h i
    rw [show rep i = rep j from eq] at w
    exact p.unique i hi j hj (w.trans (h j).symm)
  have v := nodup_le nd (m:=xs) (by
    intro x hx
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
    exact (cover y).choose_spec.1)
  rw [List.length_map] at v
  exact v

theorem comparison_rank (e : Enumeration l) {xs : List B} (a : Enumeration xs)
    {Q : Family B} {f : B → A}
    (map : ∀ i j, Same Q i j → Same P (f i) (f j))
    {extra : List A} (enough : ∀ i, (∃ t, Same P i (f t)) ∨ ∃ j ∈ extra, Same P i j) :
    rank l P ≤ rank xs Q + extra.length := by
  let reps := representatives Q xs
  have h : rank l P ≤ (reps.map f ++ extra).length := by
    apply cover_rank e
    intro i
    rcases enough i with ⟨t,ht⟩|⟨j,hj,k⟩
    · obtain ⟨u,hu,k⟩ := (a.reps Q).full t
      exact ⟨f u,List.mem_append_left _ (List.mem_map.mpr ⟨u,hu,rfl⟩),
        ht.trans (map _ _ k)⟩
    exact ⟨j,List.mem_append_right _ hj,k⟩
  rw [List.length_append,List.length_map] at h
  exact h

theorem fixed_size {p : A → A} (e : Enumeration l) (inj : Function.Injective p)
    (n : Nat) (each : ∀ x, ∃ t, Circuit p t ∧ t.Nodup ∧ x ∈ t ∧ t.length = n) :
    n * rank l (Fixed p) = l.length := by
  obtain ⟨ls,q,cycles,size⟩ := e.orbits inj
  have eq (b : List A) (h : b ∈ ls) : b.length = n := by
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (cycles _ h).ne
    obtain ⟨t,lap,nd,k,len⟩ := each x
    have nb := (List.pairwise_flatten.mp (e.nd.perm q.symm)).1 _ h
    have perm : b.Perm t := perm_of_nodup nb nd (fun y =>
      ((cycles _ h).eq_orbit inj nb hx).symm.trans (lap.eq_orbit inj nd k))
    exact perm.length_eq.trans len
  rw [size,← q.length_eq]
  clear q size cycles
  induction ls with
  | nil => simp
  | cons t ts ih =>
    have q := ih (fun a h => eq a (List.mem_cons_of_mem _ h))
    rw [List.length_cons,Nat.mul_succ,List.flatten_cons,List.length_append,eq t (by simp)]
    omega

theorem fixed_pairs {p : A → A} (e : Enumeration l)
    (inv : ∀ x, p (p x) = x) (ne : ∀ x, p x ≠ x) :
    2 * rank l (Fixed p) = l.length := by
  refine fixed_size e (injective_of_twice inv) _ fun x => ⟨[x,p x],⟨by simp,⟨x,?_⟩⟩,
    by simp [Ne.symm (ne x)],by simp,rfl⟩
  exact .cons (.cons (by rw [inv]; exact .nil _))

theorem fixed_four {p : A → A} (e : Enumeration l) (inj : Function.Injective p)
    (four : ∀ x, p (p (p (p x))) = x) (nd : ∀ x, [x,p x,p (p x),p (p (p x))].Nodup) :
    4 * rank l (Fixed p) = l.length := by
  refine fixed_size e inj _ fun x => ⟨[x,p x,p (p x),p (p (p x))],
    ⟨by simp,⟨x,?_⟩⟩,nd x,by simp,rfl⟩
  exact .cons (.cons (.cons (.cons (by rw [four];exact .nil _))))

def picked (xs : List A) (p : A → Prop) := xs.filter (fun i => decide (p i))

theorem mem_picked {p : A → Prop} {i : A} : i ∈ picked l p ↔ i ∈ l ∧ p i := by simp [picked]

theorem picked_length (l : List A) (p : A → Prop) :
    (picked l p).length + (picked l fun x => ¬p x).length = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    unfold picked at *
    by_cases h : p x <;> simp [h] at ih ⊢ <;> omega

theorem typed_sublist {p : A → Prop} (e : Enumeration l)
    {xs : List {x // p x}} (k : Enumeration xs) :
    (xs.map Subtype.val).Perm (picked l p) := by
  refine perm_of_nodup (nodup_map k.nd fun _ _ h => Subtype.ext h)
    (List.Pairwise.filter _ e.nd) ?_
  intro i
  rw [mem_picked,List.mem_map]
  constructor
  · rintro ⟨x,_,rfl⟩
    exact ⟨e.complete _,x.property⟩
  · rintro ⟨_,h⟩
    exact ⟨⟨i,h⟩,k.complete _,rfl⟩

end
end Negami

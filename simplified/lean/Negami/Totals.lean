import Negami.Sphere

namespace Negami
set_option autoImplicit false
noncomputable section
open scoped Classical
variable {A : Type} {l k : List A} {u v : A → Int}

def total (l : List A) (w : A → Int) := (l.map w).sum

@[simp] theorem total_nil (w : A → Int) : total [] w = 0 := rfl
@[simp] theorem total_cons (x : A) (l : List A) (w : A → Int) :
    total (x::l) w = w x + total l w := by simp [total]

theorem total_congr (h : ∀ x ∈ l, u x = v x) : total l u = total l v :=
  congrArg List.sum (List.map_congr_left h)

theorem total_perm (p : l.Perm k) (u : A → Int) : total l u = total k u := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [total_cons,ih]
  | swap => simp [Int.add_left_comm]
  | trans _ _ ih ih' => exact ih.trans ih'

theorem total_reindex (h : Enumeration l) {f : A → A} (inj : Function.Injective f) (u : A → Int) :
    total l (fun x => u (f x)) = total l u := by
  have e := total_perm (h.perm inj) u
  simpa only [total,List.map_map,Function.comp_def] using e

@[simp] theorem total_append (l k : List A) (w : A → Int) :
    total (l++k) w = total l w + total k w := by simp [total]

theorem total_add (l : List A) (w v : A → Int) :
    total l (fun x => w x + v x) = total l w + total l v := by
  induction l with
  | nil => simp
  | cons a l ih => rw [total_cons,total_cons,total_cons,ih];omega

theorem total_sub (l : List A) (w v : A → Int) :
    total l (fun x => w x - v x) = total l w - total l v := by
  induction l with
  | nil => simp
  | cons a l ih => rw [total_cons,total_cons,total_cons,ih];omega

theorem total_cancel (e : Enumeration l) {f : A → A} (inj : Function.Injective f)
    (h : ∀ x, u (f x) = -u x) : total l u = 0 := by
  have k := total_reindex e inj u
  have s : total l (fun x => u (f x)) + total l u = 0 := by
    clear e k
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [total_cons,total_cons,h]
      omega
  omega

theorem total_zero (h : ∀ i ∈ l, u i = 0) : total l u = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [total_cons,h x (by simp),ih (fun i k => h i (List.mem_cons_of_mem _ k))]
    rfl

theorem total_pieces {ls : List (List A)} (h : ∀ t ∈ ls, total t u = 0) :
    total ls.flatten u = 0 := by
  induction ls with
  | nil => rfl
  | cons t ts ih =>
    rw [List.flatten_cons,total_append,h t (by simp),ih (fun _ w => h _ (List.mem_cons_of_mem _ w))]
    rfl

def restrict (w : A → Int) (S : A → Prop) (x : A) : Int := if S x then w x else 0

theorem subtract_sets (w : A → Int) (l : List A) (S T : A → Prop) :
    total l (restrict w S) + total l (restrict w (fun i => T i ∧ ¬S i)) =
      total l (restrict w T) + total l (restrict w (fun i => S i ∧ ¬T i)) := by
  rw [← total_add,← total_add]
  apply total_congr
  intro i _
  by_cases a : T i <;> by_cases b : S i <;> simp [restrict,a,b]

theorem Fixed.diff {p : A → A} {S T : A → Prop} (s : Fixed p S) (t : Fixed p T) :
    Fixed p (fun i => S i ∧ ¬ T i) :=
  fun i => and_congr (s i) (not_congr (t i))

theorem Fixed.neg {p : A → A} {S : A → Prop} (s : Fixed p S) :
    Fixed p (fun i => ¬ S i) := fun i => not_congr (s i)

theorem total_from_orbits {r : A → A} (e : Enumeration l) (inj : Function.Injective r)
    (h : ∀ t, Circuit r t → t.Nodup → total t u = 0)
    {S : A → Prop} (s : Fixed r S) : total l (restrict u S) = 0 := by
  obtain ⟨ls,p,cyc,_⟩ := e.orbits inj
  rw [← total_perm p]
  apply total_pieces
  intro t ht
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ (cyc t ht).ne
  by_cases m : S i
  · have a : total t (restrict u S) = total t u :=
      total_congr fun j hj => by simp [restrict,(s.const (cyc t ht) hi hj).mp m]
    exact a.trans (h t (cyc t ht) ((List.pairwise_flatten.mp (e.nd.perm p.symm)).1 _ ht))
  · exact total_zero fun j hj => by simp [restrict,mt (s.const (cyc t ht) hi hj).mpr m]

end
end Negami

import Negami.Finite

namespace Negami
set_option autoImplicit false

inductive Along {A : Type} (f : A → A) : A → List A → A → Prop where
| nil (x : A) : Along f x [] x
| cons {x y : A} {l : List A} : Along f (f x) l y → Along f x (x::l) y

variable {A : Type} {f : A → A} {x y z : A} {l m : List A}

theorem Along.append (p : Along f x l y) (q : Along f y m z) :
    Along f x (l ++ m) z := by
  induction p with
  | nil => exact q
  | cons _ ih => exact .cons (ih q)

theorem Along.cut (p : Along f x l y) {a b : List A} (h : l = a ++ b) :
    ∃ u, Along f x a u ∧ Along f u b y := by
  induction p generalizing a with
  | nil =>
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp h.symm
    exact ⟨_,.nil _,.nil _⟩
  | cons p ih =>
    cases a with
    | nil => rw [List.nil_append] at h; subst b; exact ⟨_,.nil _,.cons p⟩
    | cons k a =>
      simp only [List.cons_append,List.cons.injEq] at h
      obtain ⟨rfl,h⟩ := h
      obtain ⟨u,w,v⟩ := ih h
      exact ⟨u,.cons w,v⟩

theorem Along.empty (p : Along f x [] y) : x = y := by cases p; rfl

theorem Along.start (p : Along f x l y) (ne : l ≠ []) : x ∈ l := by
  cases p with
  | nil => contradiction
  | cons => simp

theorem Along.rotate (p : Along f x l x) (hy : y ∈ l) :
    ∃ t, (y::t).Perm l ∧ Along f y (y::t) y := by
  obtain ⟨a,b,e⟩ := List.append_of_mem hy
  obtain ⟨u,s,r⟩ := p.cut e
  have : u = y := by cases r; rfl
  subst u
  exact ⟨b++a,by rw [e]; exact List.perm_append_comm (l₁:=y::b),r.append s⟩

theorem Along.stays (p : Along f x l y) {P : A → Prop}
    (h : P x) (step : ∀ i, P i → P (f i)) : P y ∧ ∀ i ∈ l, P i := by
  induction p with
  | nil => exact ⟨h,by simp⟩
  | cons _ ih =>
    obtain ⟨endP,rest⟩ := ih (step _ h)
    exact ⟨endP,fun i hi => (List.mem_cons.mp hi).elim (fun e => e.symm ▸ h) (rest i)⟩

theorem Along.target (p : Along f x l y) {P : A → Prop} (h : P x)
    (step : ∀ i ∈ l, P i → P (f i)) : P y := by
  induction p with
  | nil => exact h
  | cons _ ih => exact ih (step _ (by simp) h) (fun i hi => step i (List.mem_cons_of_mem _ hi))

theorem Along.compare (p : Along f x l y) (q : Along f x m z) :
    (∃ t, m = l ++ t ∧ Along f y t z) ∨ (∃ t, l = m ++ t ∧ Along f z t y) := by
  induction p generalizing m with
  | nil => exact .inl ⟨_,rfl,q⟩
  | cons p ih =>
    cases q with
    | nil => exact .inr ⟨_,rfl,.cons p⟩
    | cons q =>
      rcases ih q with ⟨t,e,h⟩|⟨t,e,h⟩
      · exact .inl ⟨t,by rw [List.cons_append,e],h⟩
      · exact .inr ⟨t,by rw [List.cons_append,e],h⟩

-- A nonempty closed walk contains a full lap of the simple orbit,
-- leaving another closed walk with the same base point.
theorem Along.lap (p : Along f x l x) (nd : l.Nodup) (q : Along f x m x) (ne : m ≠ []) :
    ∃ t, m = l ++ t ∧ Along f x t x := by
  rcases p.compare q with h|⟨t,e,r⟩
  · exact h
  by_cases ht : t = []
  · rw [ht,List.append_nil] at e
    exact ⟨[],by simp [e],.nil _⟩
  rw [e] at nd
  exact False.elim ((List.nodup_append.mp nd).2.2 _ (q.start ne) _ (r.start ht) rfl)

structure Circuit (f : A → A) (l : List A) : Prop where
  ne : l ≠ []
  closed : ∃ x, Along f x l x

namespace Circuit

theorem rotate (p : Circuit f l) (hy : y ∈ l) :
    ∃ t, (y::t).Perm l ∧ Along f y (y::t) y :=
  p.closed.choose_spec.rotate hy

theorem next (p : Circuit f l) (hx : x ∈ l) : f x ∈ l := by
  obtain ⟨t,e,h⟩ := p.rotate hx
  apply e.mem_iff.mp
  cases h with
  | cons r =>
    by_cases ne : t = []
    · subst t
      exact List.mem_cons.mpr (.inl r.empty)
    exact List.mem_cons_of_mem _ (r.start ne)

theorem perm (p : Circuit f l) (inj : Function.Injective f) (nd : l.Nodup) :
    (l.map f).Perm l := by
  refine nodup_perm (nodup_map nd inj) ?_ (by simp)
  intro x hx
  obtain ⟨y,mem,rfl⟩ := List.mem_map.mp hx
  exact p.next mem

theorem prev (p : Circuit f l) (inj : Function.Injective f) (nd : l.Nodup)
    (hx : f x ∈ l) : x ∈ l := by
  obtain ⟨i,mem,e⟩ := List.mem_map.mp ((p.perm inj nd).mem_iff.mpr hx)
  exact inj e ▸ mem

theorem all_from (p : Circuit f l) (hx : x ∈ l)
    {P : A → Prop} (base : P x) (step : ∀ i, P i → P (f i)) : ∀ i ∈ l, P i := by
  obtain ⟨t,prm,r⟩ := p.rotate hx
  exact fun i hi => (r.stays base step).2 i (prm.mem_iff.mpr hi)

end Circuit

private theorem orbit_search (keep : ∀ i ∈ m, f i ∈ m)
    (n : Nat) (p : Along f x l y) (nd : l.Nodup) (inc : ∀ i ∈ l, i ∈ m)
    (cur : y ∈ m) (bound : m.length < l.length + n) :
    ∃ k, Circuit f k ∧ k.Nodup ∧ ∀ i ∈ k, i ∈ m := by
  induction n generalizing l y with
  | zero =>
    have := nodup_le nd inc
    omega
  | succ n ih =>
    by_cases h : y ∈ l
    · obtain ⟨a,b,e⟩ := List.append_of_mem h
      obtain ⟨u,_,r⟩ := p.cut e
      have : u = y := by cases r; rfl
      subst u
      rw [e] at nd inc
      exact ⟨_, ⟨by simp,⟨y,r⟩⟩, (List.nodup_append.mp nd).2.1,
        fun i hi => inc i (List.mem_append_right _ hi)⟩
    · apply ih (p.append (.cons (.nil (f y)))) _ _ (keep _ cur)
      · simp; omega
      · simp [List.nodup_append,nd]
        exact fun i hi e => h (e ▸ hi)
      · intro i hi
        rcases List.mem_append.mp hi with k|k
        · exact inc i k
        · simpa using (show i = y by simpa using k) ▸ cur

theorem circuits {m : List A} (inj : Function.Injective f) (nd : m.Nodup)
    (keep : ∀ x ∈ m, f x ∈ m) :
    ∃ fs : List (List A), fs.flatten.Perm m ∧ ∀ t ∈ fs, Circuit f t := by
  by_cases ne : m = []
  · exact ⟨[],by simp [ne],by simp⟩
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil m ne
  obtain ⟨l,lap,nl,sub⟩ := orbit_search keep (m.length+1) (.nil x) (by simp) (by simp) hx (by simp)
  obtain ⟨r,h⟩ := perm_rest nl sub
  obtain ⟨_,nr,disj⟩ := List.nodup_append.mp (nd.perm h)
  have kr (y : A) (hy : y ∈ r) : f y ∈ r := by
    have u := h.mem_iff.mp (keep _ (h.mem_iff.mpr (List.mem_append_right _ hy)))
    exact (List.mem_append.mp u).resolve_left (fun v => disj _ (lap.prev inj nl v) _ hy rfl)
  have smaller : r.length < m.length := by
    rw [h.length_eq,List.length_append]
    have := (List.length_pos_iff.mpr lap.ne)
    omega
  obtain ⟨ls,prm,good⟩ := circuits inj nr kr
  exact ⟨l::ls, (List.Perm.append_left l prm).trans h.symm, fun i hi =>
    (List.mem_cons.mp hi).elim (fun e => e.symm ▸ lap) (good i)⟩
termination_by m.length

end Negami

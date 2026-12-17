import Std

namespace Negami
set_option autoImplicit false

variable {A B : Type} {l m : List A}

structure Enumeration (l : List A) : Prop where
  nd : l.Nodup
  complete : ∀ x, x ∈ l

theorem nodup_map (nd : l.Nodup) {f : A → B} (inj : Function.Injective f) :
    (l.map f).Nodup :=
  List.pairwise_map.mpr (List.Pairwise.imp (fun h e => h (inj e)) nd)

theorem perm_rest (nd : l.Nodup) (sub : ∀ x ∈ l, x ∈ m) : ∃ r, m.Perm (l ++ r) := by
  induction l generalizing m with
  | nil => exact ⟨m,by simp⟩
  | cons x xs ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨a,b,rfl⟩ := List.append_of_mem (sub x (by simp))
    have middle : (a ++ x::b).Perm (x::(a++b)) := List.perm_middle
    have inner (u : A) (hu : u ∈ xs) : u ∈ a ++ b := by
      have mem := middle.mem_iff.mp (sub u (List.mem_cons_of_mem _ hu))
      rcases List.mem_cons.mp mem with rfl|k
      · contradiction
      exact k
    obtain ⟨r,p⟩ := ih tail inner
    exact ⟨r, middle.trans (.cons _ p)⟩

theorem nodup_le (nd : l.Nodup) (sub : ∀ x ∈ l, x ∈ m) : l.length ≤ m.length := by
  obtain ⟨r,p⟩ := perm_rest nd sub
  simp [p.length_eq]

theorem nodup_perm (nd : l.Nodup) (sub : ∀ x ∈ l, x ∈ m)
    (len : m.length ≤ l.length) : l.Perm m := by
  obtain ⟨r,p⟩ := perm_rest nd sub
  rw [p.length_eq,List.length_append] at len
  have h : r = [] := List.length_eq_zero_iff.mp (by omega)
  simpa [h] using p.symm

theorem Enumeration.unique (a : Enumeration l) (b : Enumeration m) : l.Perm m :=
  nodup_perm a.nd (fun x _ => b.complete x) (nodup_le b.nd (fun x _ => a.complete x))

theorem Enumeration.perm (a : Enumeration l) {f : A → A} (inj : Function.Injective f) :
    (l.map f).Perm l :=
  nodup_perm (nodup_map a.nd inj) (fun x _ => a.complete x) (by simp)

theorem Enumeration.select (a : Enumeration l) (p : A → Prop) :
    ∃ xs : List {x // p x}, Enumeration xs ∧
      ∀ test : A → Bool, (∀ x, test x = true ↔ p x) → xs.length = l.countP test := by
  classical
  let k := l.filter (fun x => decide (p x))
  let items := k.attach.map fun i => (⟨i.val, by simpa using (List.mem_filter.mp (show i.val ∈ l.filter (fun x => decide (p x)) from i.property)).2⟩ :
    {x // p x})
  have prj : items.map Subtype.val = k := by simp [items, Function.comp_def]
  refine ⟨items, ⟨?_,?_⟩,?_⟩
  · have h : (items.map Subtype.val).Nodup := prj.symm ▸ List.Pairwise.filter _ a.nd
    exact List.Pairwise.imp (fun ne e => ne (congrArg _ e)) (List.pairwise_map.mp h)
  · intro x
    have h : x.val ∈ items.map Subtype.val := by
      rw [prj]
      simp [k,a.complete,x.property]
    obtain ⟨y,mem,e⟩ := List.mem_map.mp h
    exact (Subtype.ext e : y=x) ▸ mem
  · intro test h
    have e : l.filter test = k := List.filter_congr (by
      intro x _
      exact Bool.eq_iff_iff.mpr (by simpa using h x))
    simp [List.countP_eq_length_filter, e, items]

-- In a finite set a chain with at most one predecessor, starting
-- at a point with no predecessor, cannot advance indefinitely.
theorem finite_descent (a : Enumeration l) (step : A → A → Prop)
    (unique : ∀ {x y z}, step x z → step y z → x = y)
    (bad : A → Prop) (move : ∀ x, bad x → ∃ y, step x y ∧ bad y)
    {x : A} (origin : ∀ z, ¬step z x) : ¬bad x := by
  intro hx
  obtain ⟨xs,all,_⟩ := a.select bad
  have dest (i : {x // bad x}) : ∃ j : {x // bad x}, step i.val j.val := by
    obtain ⟨y,p,q⟩ := move _ i.property
    exact ⟨⟨y,q⟩,p⟩
  let f (i : {x // bad x}) := (dest i).choose
  have inj : Function.Injective f := fun i j e => Subtype.ext
    (unique (z := (f i).val) (dest i).choose_spec (by rw [e]; exact (dest j).choose_spec))
  obtain ⟨k,_,hk⟩ := List.mem_map.mp ((all.perm inj).mem_iff.mpr (all.complete ⟨x,hx⟩))
  exact origin _ (show step k.val x by
    have := (show step k.val (f k).val from (dest k).choose_spec)
    rw [hk] at this
    exact this)

end Negami

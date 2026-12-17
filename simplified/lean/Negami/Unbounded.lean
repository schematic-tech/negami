import Negami.Translate
import Negami.Diagram
import Negami.Rates

namespace Negami
set_option autoImplicit false

structure Leg (X : Type) where
  angle : Angle X
  backwards : Bool
  groups : Nat

variable {X : Type}

def Leg.source (D : Diagram X) (l : Leg X) := D.rev (l.angle.orient l.backwards).a
def Leg.dest (l : Leg X) := (l.angle.orient l.backwards).b
def Leg.follow (D : Diagram X) (l : Leg X) (f : Frame) :=
  readLong (D.raw (Leg.source D l)) l.groups l.angle.turn f

-- An actual traversal may contain any number of complete triples.
-- Its given starting frame need not be the canonical one.
inductive Track (D : Diagram X) :
    X → Frame → List (Leg X) → X → Frame → Bag → Prop where
| nil (x : X) (f : Frame) : Track D x f [] x f zero
| step {f g : Frame} {z : X} {b : Bag} {l : List (Leg X)} (e : Leg X)
    (ok : Admissible (D.raw (e.source D)) e.groups)
    (tail : Track D e.dest (e.follow D f).frame l z g b) :
    Track D (e.source D) f (e::l) z g ((e.follow D f).tally +. b)

namespace Track
variable {D : Diagram X} {x y z : X} {f g k : Frame} {b c : Bag} {l r : List (Leg X)}

theorem append (a : Track D x f l y g b) (d : Track D y g r z k c) :
    Track D x f (l++r) z k (b +. c) := by
  induction a with
  | nil => simpa using d
  | step e ok _ ih =>
    rw [List.cons_append,Bag.assoc]
    exact .step _ ok (ih d)

theorem cut (a : Track D x f l z k b) (hf : f ∈ frames)
    {u v : List (Leg X)} (eq : l = u ++ v) :
    ∃ y g r s, Track D x f u y g r ∧ g ∈ frames ∧ Track D y g v z k s ∧ r +. s = b := by
  induction a generalizing u with
  | nil =>
    have h := List.append_eq_nil_iff.mp eq.symm
    rw [h.1,h.2]
    exact ⟨_,_,_,_,.nil _ _,hf,.nil _ _,rfl⟩
  | @step f g z c l e ok tail ih =>
    cases u with
    | nil =>
      simp only [List.nil_append] at eq
      subst v
      exact ⟨_,_,_,_,.nil _ _,hf,.step _ ok tail,Bag.zero_add _⟩
    | cons s u =>
      simp only [List.cons_append,List.cons.injEq] at eq
      obtain ⟨rfl,eq⟩ := eq
      obtain ⟨y,k,r,t,h,hk,j,hb⟩ := ih (step_mem hf _ _ _) eq
      exact ⟨y,k,_,t,.step _ ok h,hk,j,by rw [Bag.assoc,hb]⟩

theorem translate (a : Track D x f l y g b) (hf : f ∈ frames)
    {p : Nat → Nat} (m : Renaming p) :
    ∃ c, Track D x (rename p f) l y (rename p g) c ∧ Counts p b c := by
  induction a with
  | nil => exact ⟨zero,.nil _ _,Counts.base p 0 0⟩
  | @step f g z b l e ok tail ih =>
    have t : Translates p (e.follow D f) (e.follow D (rename p f)) :=
      Translates.long m hf _ _ _
    obtain ⟨c,r,h⟩ := ih t.valid
    rw [← t.frame] at r
    exact ⟨_,.step _ ok r,t.payload.add h⟩

theorem front (a : Track D x f l y g b) {test : X → Prop} (last : test y)
    (all : ∀ e ∈ l, test (e.source D)) : test x := by
  cases a with
  | nil => exact last
  | step e _ _ => exact all e (by simp)

theorem reduce (a : Track D x f l y g b) (hf : f ∈ frames) {test : X → Prop}
    (last : test y) (all : ∀ e ∈ l, test (e.source D)) :
    ∃ c, Route D test x f (l.map Leg.angle) y g c ∧ Growth c b := by
  induction a with
  | nil => exact ⟨zero,.empty _ _,Growth.refl zero⟩
  | @step f g z b l e ok tail ih =>
    have sub : ∀ j ∈ l, test (j.source D) := fun j hj => all j (List.mem_cons_of_mem _ hj)
    have t := shorten e.angle.turn hf ok
    obtain ⟨c,r,k⟩ := ih (step_mem hf _ _ _) last sub
    unfold Leg.follow at r
    rw [t.1] at r
    exact ⟨_,.step e.backwards rfl rfl (all e (by simp)) (tail.front last sub) r,
      t.2.combine k⟩

end Track

theorem Bag.comm (a b : Bag) : a +. b = b +. a := by
  simp [Bag.add,Nat.add_comm,Nat.or_comm]

theorem least {Y : Type} (cost : Y → Nat) {l : List Y} (ne : l ≠ []) :
    ∃ y ∈ l, ∀ x ∈ l, cost y ≤ cost x := by
  induction l with
  | nil => contradiction
  | cons h t ih =>
    by_cases e : t = []
    · subst t
      exact ⟨h, by simp, by simp⟩
    obtain ⟨x,hx,r⟩ := ih e
    by_cases p : cost h ≤ cost x
    · refine ⟨h, by simp,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact Nat.le_refl _
      · exact Nat.le_trans p (r y hy)
    · refine ⟨x,List.mem_cons_of_mem _ hx,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · omega
      · exact r y hy

def LongFace (D : Diagram X) (l : List (Angle X)) : Prop :=
  ∃ path : List (Leg X), path ≠ [] ∧ path.map Leg.angle = l ∧
    ∃ s f b, f ∈ frames ∧ Track D s f path s f b ∧ Balanced b

theorem LongFace.short {D : Diagram X} {l : List (Angle X)} (h : LongFace D l) :
    Facial D l := by
  obtain ⟨path,ne,rfl,s,f,b,hf,t,bal⟩ := h
  refine ⟨by simpa using ne, ?_⟩
  intro rank
  obtain ⟨e,mem,minimal⟩ := least (fun a : Leg X => rank (a.source D)) ne
  obtain ⟨p,q,eq⟩ := List.append_of_mem mem
  obtain ⟨y,g,u,v,front,hg,rest,hv⟩ := t.cut hf eq
  have hy : y = e.source D := by cases rest; rfl
  subst y
  have h₁ : Balanced (v +. u) := by rw [Bag.comm,hv]; exact bal
  obtain ⟨m,relabel⟩ := normalization hg
  obtain ⟨a,cycle,counts⟩ := (rest.append front).translate hg m
  rw [relabel] at cycle
  have all : ∀ l ∈ (e::q) ++ p, rank (e.source D) ≤ rank (l.source D) := by
    intro x hx
    apply minimal x
    rw [eq]
    exact List.perm_append_comm.mem_iff.mp hx
  obtain ⟨c,route,growth⟩ := cycle.reduce first_in (test := fun i => rank (e.source D) ≤ rank i)
    (Nat.le_refl _) all
  refine ⟨p.map Leg.angle, (e::q).map Leg.angle, e.source D, c, ?_,
    growth.passes (counts.balanced m h₁),?_⟩
  · rw [eq,List.map_append]
  · rw [List.map_append] at route
    exact route

-- For a disk of j triangles, removable triples are counted from
-- n = floor(j/2)-1 on each side. If present, the additional y-y
-- corner is read separately by Link.read.
def keep (n : Nat) := if n = 0 then 0 else 1 + (n-1)%3
def removed (n : Nat) := (n-1)/3

theorem decomposition (n : Nat) :
    n = 3 * removed n + keep n ∧ keep n ≤ 3 ∧ (removed n = 0 ∨ 0 < keep n) := by
  unfold removed keep
  split <;> omega

structure Unshortened (D : Diagram X) : Prop extends Skeleton D where
  faces : ∀ l ∈ D.faces, LongFace D l

theorem Unshortened.reduce {D : Diagram X} (h : Unshortened D) : Legal D :=
  ⟨h.toSkeleton, fun _ hl => (h.faces _ hl).short⟩

end Negami

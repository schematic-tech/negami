import Negami.Cycles

namespace Negami
set_option autoImplicit false

/-- The darts at a vertex point outwards. Corner d is between d and r d.
A face enters along d and departs along r d, so that e (r d) is its
next corner. The only global surface assumption is the Euler count
4 F ≥ #darts + 8, allowing a union of four-valent spherical maps. -/
structure Rim (A : Type) where
  r : A → A
  e : A → A
  lab : A → Nat
  dot : A → Bool
  faces : List (List A)
  finite : Enumeration faces.flatten
  cycle : ∀ l ∈ faces, Circuit (fun d => e (r d)) l
  sphere : faces.flatten.length + 8 ≤ 4 * faces.length
  rotate : ∀ d, r (r (r (r d))) = d
  reverse : ∀ d, e (e d) = d
  constant : ∀ d, lab (r d) = lab d
  small : ∀ d, lab d < 6
  parts : ∀ d, lab d / 2 ≠ lab (e d) / 2
  beside : ∀ d, lab (e d) ≠ lab (e (r d))
  across : ∀ d, lab (e d) ≠ lab (e (r (r d)))
  one : ∀ d, (dot d).toNat + (dot (r d)).toNat +
    (dot (r (r d))).toNat + (dot (r (r (r d)))).toNat = 1
  balanced : ∀ l ∈ faces, ∀ i < 6, ∀ j < 6,
    (l.countP fun d => dot d && lab d == i) =
    (l.countP fun d => dot d && lab d == j)

namespace Rim
variable {A : Type} (Q : Rim A)

def darts := Q.faces.flatten
def h (d : A) := Q.r (Q.r d)
def l (d : A) := Q.r (Q.h d)
def n (d : A) := Q.lab (Q.e d)
def f (d : A) := Q.e (Q.r d)

@[simp] theorem rr (d : A) : Q.r (Q.r d) = Q.h d := rfl
@[simp] theorem rh (d : A) : Q.r (Q.h d) = Q.l d := rfl
@[simp] theorem rl (d : A) : Q.r (Q.l d) = d := Q.rotate d
@[simp] theorem hr (d : A) : Q.h (Q.r d) = Q.l d := rfl
@[simp] theorem hh (d : A) : Q.h (Q.h d) = d := Q.rotate d
@[simp] theorem hl (d : A) : Q.h (Q.l d) = Q.r d := congrArg Q.r (Q.rl d)
@[simp] theorem lr (d : A) : Q.l (Q.r d) = d := Q.rotate d
@[simp] theorem lh (d : A) : Q.l (Q.h d) = Q.r d := congrArg Q.r (Q.hh d)
@[simp] theorem ll (d : A) : Q.l (Q.l d) = Q.h d := congrArg Q.h (Q.rl d)
@[simp] theorem ee (d : A) : Q.e (Q.e d) = d := Q.reverse d
@[simp] theorem fl (d : A) : Q.f (Q.l d) = Q.e d := by simp [f]
@[simp] theorem ef (d : A) : Q.e (Q.f d) = Q.r d := Q.reverse _
@[simp] theorem lab_r (d : A) : Q.lab (Q.r d) = Q.lab d := Q.constant d
@[simp] theorem lab_h (d : A) : Q.lab (Q.h d) = Q.lab d := by rw [h,lab_r,lab_r]
@[simp] theorem lab_l (d : A) : Q.lab (Q.l d) = Q.lab d := by rw [l,lab_r,lab_h]
@[simp] theorem lab_e (d : A) : Q.lab (Q.e d) = Q.n d := rfl
@[simp] theorem lab_f (d : A) : Q.lab (Q.f d) = Q.n (Q.r d) := rfl
@[simp] theorem n_e (d : A) : Q.n (Q.e d) = Q.lab d := congrArg Q.lab (Q.ee d)
@[simp] theorem n_f (d : A) : Q.n (Q.f d) = Q.lab d := by rw [f,n_e,lab_r]

theorem inj_e : Function.Injective Q.e := fun _ _ eq => by simpa using congrArg Q.e eq
theorem inj_r : Function.Injective Q.r := fun _ _ eq => by simpa using congrArg Q.l eq
theorem inj_l : Function.Injective Q.l := fun _ _ eq => by simpa using congrArg Q.r eq
theorem inj_h : Function.Injective Q.h := fun _ _ eq => by simpa using congrArg Q.h eq
theorem inj_f : Function.Injective Q.f := fun _ _ eq => Q.inj_r (Q.inj_e eq)
theorem ne_r (d : A) : d ≠ Q.r d := fun eq => Q.beside d (congrArg Q.n eq)
theorem ne_f (d : A) : d ≠ Q.f d := fun eq => Q.parts (Q.r d)
  (by have h := congrArg Q.lab eq; simp at h; simp [h])
theorem ne_ff (d : A) : d ≠ Q.f (Q.f d) := by
  intro eq
  have h := congrArg Q.n eq
  rw [n_f,lab_f] at h
  exact Q.beside d h

theorem containing (d : A) : ∃ t ∈ Q.faces, d ∈ t :=
  List.mem_flatten.mp (Q.finite.complete d)

theorem closed {t : List A} (ht : t ∈ Q.faces) : Circuit Q.f t := Q.cycle t ht
theorem nodup {t : List A} (ht : t ∈ Q.faces) : t.Nodup :=
  (List.pairwise_flatten.mp Q.finite.nd).1 t ht

theorem size {t : List A} (ht : t ∈ Q.faces) : 3 ≤ t.length := by
  obtain ⟨d,r⟩ := (Q.closed ht).closed
  cases t with
  | nil => exact False.elim ((Q.closed ht).ne rfl)
  | cons a us =>
    cases r with
    | cons s =>
      cases us with
      | nil => exact False.elim (Q.ne_f _ s.empty.symm)
      | cons b us =>
        cases s with
        | cons v =>
          cases us with
          | nil => exact False.elim (Q.ne_ff _ v.empty.symm)
          | cons => simp

def T (d : A) : Prop := Q.f (Q.f (Q.f d)) = d

@[simp] theorem tf (d : A) : Q.T (Q.f d) ↔ Q.T d :=
  ⟨fun h => Q.inj_f h,fun h => congrArg Q.f h⟩

@[simp] theorem te (d : A) : Q.T (Q.e d) ↔ Q.T (Q.l d) := by
  simpa using Q.tf (Q.l d)

@[simp] theorem tle (d : A) : Q.T (Q.l (Q.e d)) ↔ Q.T d := by
  simpa only [Q.ee] using (Q.te (Q.e d)).symm

theorem triangle {d : A} (t : Q.T d) : Q.f (Q.f d) = Q.l (Q.e d) :=
  Q.inj_f (by rw [fl,ee];exact t)

theorem third {d : A} (t : Q.T d) : Q.r (Q.f d) = Q.e (Q.l (Q.e d)) := by
  rw [← Q.triangle t,ef]

theorem triangle_size {d : A} {u : List A} (hu : u ∈ Q.faces) (hd : d ∈ u) :
    Q.T d ↔ u.length = 3 := by
  obtain ⟨l,p,r⟩ := (Q.closed hu).rotate hd
  rw [← p.length_eq]
  cases r with
  | cons r =>
    cases l with
    | nil => exact False.elim (Q.ne_f d r.empty.symm)
    | cons a l =>
      cases r with
      | cons s =>
        cases l with
        | nil => exact False.elim (Q.ne_ff d s.empty.symm)
        | cons b v =>
          cases s with
          | cons a =>
            by_cases e : v = []
            · subst v
              exact ⟨fun _ => rfl,fun _ => a.empty⟩
            have h := List.nodup_cons.mp ((Q.nodup hu).perm p.symm)
            have ht : ¬Q.T d := fun t => h.1
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (t ▸ a.start e)))
            simp [ht,e]

end Rim
end Negami

import Negami.Machine

namespace Negami
set_option autoImplicit false

def bill {X : Type} (p : X → Nat) (l : List X) := (l.map p).sum

theorem bill_perm {X : Type} {p : X → Nat} {l r : List X} (h : l.Perm r) :
    bill p l = bill p r := by
  unfold bill
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [Nat.add_left_comm]
  | trans _ _ ih ih' => exact ih.trans ih'

theorem bill_pos {X : Type} {p : X → Nat} {l : List X}
    (ne : l ≠ []) (pos : ∀ a ∈ l, 0 < p a) : 0 < bill p l := by
  cases l with
  | nil => contradiction
  | cons x xs =>
    have h := pos x (by simp)
    simp only [bill,List.map_cons,List.sum_cons]
    omega

theorem bill_upper {X Y : Type} (p : Y → Nat) (loc : X → List Y) (q : Nat) (l : List X)
    (each : ∀ x ∈ l, 2 * bill p (loc x) ≤ q) :
    2 * bill p (l.flatMap loc) ≤ q * l.length := by
  induction l with
  | nil => simp [bill]
  | cons x xs ih =>
    have a := each x (by simp)
    have b := ih (fun y hy => each y (List.mem_cons_of_mem _ hy))
    simp only [bill, List.flatMap_cons, List.map_append, List.sum_append, List.length_cons,
      Nat.mul_succ] at *
    omega

theorem bill_lower {X : Type} (p : X → Nat) (q : Nat) (l : List (List X))
    (each : ∀ f ∈ l, q ≤ bill p f) : q * l.length ≤ bill p l.flatten := by
  induction l with
  | nil => simp [bill]
  | cons x xs ih =>
    have a := each x (by simp)
    have b := ih (fun y hy => each y (List.mem_cons_of_mem _ hy))
    simp only [bill, List.flatten_cons, List.map_append, List.sum_append, List.length_cons,
      Nat.mul_succ] at *
    omega

variable {X : Type} {D : Diagram X} {u : Stage} {f : X → Nat}
  {g : Network} {r : Rates}

def price (r : Rates) (f : X → Nat) (a : Angle X) : Nat := r.lookup (a.map f)

theorem priced_star (rep : Represents D u f) (ok : checkPrices u r g = true)
    {v : Star X} (hv : v ∈ D.vertices) :
    (∀ a ∈ v.corners D.side, 0 < price r f a) ∧
      2 * bill (price r f) (v.corners D.side) ≤ g.quota := by
  simp only [checkPrices, Bool.and_eq_true] at ok
  have a := onArray ok.2 (rep.covers v hv)
  simp only [starCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_map] at a
  have eq : (v.map f).corners u.pal.side = (v.corners D.side).map (Angle.map f) := by
    simp [Star.corners, Star.map, Angle.map, rep.side]
  rw [eq] at a
  constructor
  · intro x hx
    exact a.1 _ ⟨x.map f, List.mem_map.mpr ⟨x, hx, rfl⟩, rfl⟩
  · rw [List.map_map] at a
    exact a.2

theorem price_route (rep : Represents D u f)
    (ok : r.complete g u.pal = true) {s i j : X} {a b : Frame}
    {l : List (Angle X)} {t : Bag}
    (path : Route D (fun x => g.rank (f s) ≤ g.rank (f x)) i a l j b t)
    (start : a ∈ frames) (pos : ∀ x ∈ l, 0 < price r f x) :
    Walk g (f s) ⟨f i,number a⟩ ⟨f j,number b⟩ (bill (price r f) l) t := by
  induction path with
  | empty => exact Walk.empty _
  | @step x y z a b t w l dir hx hy lo hi tail ih =>
    have first := Rates.lookup_ok ok (pos w (by simp)) dir
    have src : u.pal.rev ((w.map f).orient dir).a = f x := by
      cases dir <;> simp [Angle.orient, Angle.swap, Angle.map, rep.rev, hx]
    have dst : ((w.map f).orient dir).b = f y := by
      cases dir <;> simp [Angle.orient, Angle.swap, Angle.map, hy]
    have edge := supports_ok first start (s := f s) (by rwa [src]) (by rwa [dst])
    dsimp only at edge
    have turn : ((w.map f).orient dir).turn = w.turn := by cases dir <;> rfl
    rw [src,dst,rep.raw,turn] at edge
    have next := ih edge.1 (fun i h => pos i (List.mem_cons_of_mem _ h))
    exact Walk.prepend edge.2 next

theorem priced_face (h : Legal D) (rep : Represents D u f)
    (a : checkPrices u r g = true) (b : checkNet g = true)
    {l : List (Angle X)} (hl : l ∈ D.faces) :
    g.quota ≤ bill (price r f) l := by
  have pos : ∀ x ∈ l, 0 < price r f x := by
    intro x hx
    have y := h.incidence.mem_iff.mpr (List.mem_flatten.mpr ⟨l,hl,hx⟩)
    obtain ⟨v,hv,mem⟩ := List.mem_flatMap.mp y
    exact (priced_star rep a hv).1 x mem
  have positive := bill_pos (h.faces l hl).1 pos
  obtain ⟨pre,post,s,record,he,pass,walk⟩ :=
    (h.faces l hl).2 (fun i => g.rank (f i))
  have rotated : l.Perm (post ++ pre) := he ▸ List.perm_append_comm
  have e := bill_perm (p := price r f) rotated
  rw [e] at positive ⊢
  simp only [checkPrices, Bool.and_eq_true,beq_iff_eq] at a
  have route := price_route rep a.1.2 walk first_in (fun i h' => pos i (rotated.mem_iff.mpr h'))
  rw [first_number] at route
  exact net_bound b (s := f s) (by rw [a.1.1.2]; exact rep.valid s) route positive pass

theorem excludes (h : Legal D) (rep : Represents D u f)
    (a : checkPrices u r g = true) (b : checkNet g = true) : False := by
  have v := bill_upper (price r f) (Star.corners D.side) g.quota D.vertices
    (fun _ hv => (priced_star rep a hv).2)
  have w := bill_lower (price r f) g.quota D.faces
    (fun _ hl => priced_face h rep a b hl)
  rw [bill_perm h.incidence] at v
  simp only [checkPrices,Bool.and_eq_true,decide_eq_true_eq] at a
  have size := Nat.mul_lt_mul_of_pos_left h.euler a.1.1.1
  rw [Nat.mul_left_comm] at size
  omega

end Negami

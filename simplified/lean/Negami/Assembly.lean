import Negami.Cubic
import Negami.Tally

namespace Negami
set_option autoImplicit false

theorem separate {A B : Type} (f g : A → List B) (l : List A) :
    (l.flatMap fun x => f x ++ g x).Perm (l.flatMap f ++ l.flatMap g) := by
  induction l with
  | nil => exact .nil
  | cons a t ih =>
    simp only [List.flatMap_cons,List.append_assoc]
    apply List.Perm.append_left
    refine (List.Perm.append_left _ ih).trans ?_
    rw [← List.append_assoc,← List.append_assoc]
    exact List.perm_append_comm.append_right _

theorem replace_flat {A B : Type} {f g : A → List B} (l : List A)
    (p : ∀ i, (f i).Perm (g i)) : (l.flatMap f).Perm (l.flatMap g) := by
  induction l with
  | nil => exact .nil
  | cons i _ ih => exact (p i).append ih

theorem flat_single {A B : Type} (f : A → B) (l : List A) :
    (l.flatMap fun i => [f i]) = l.map f := by
  induction l with
  | nil => rfl
  | cons i _ ih => simp [ih]

def thrice {A : Type} (l : List A) := l ++ (l ++ l)

theorem triple_map {A B : Type} (f g h : A → B) (l : List A) :
    (l.flatMap fun i => [f i,g i,h i]).Perm (l.map f ++ (l.map g ++ l.map h)) := by
  have a := separate (fun i => [f i]) (fun i => [g i,h i]) l
  have b := separate (fun i => [g i]) (fun i => [h i]) l
  rw [flat_single] at a
  rw [flat_single,flat_single] at b
  exact a.trans (List.Perm.append_left _ b)

namespace Cubic
variable {I : Type} {G : Cubic I}

theorem Correct.rings (u : G.Correct) {is : List I} (e : Enumeration is) :
    (is.flatMap G.ring).Perm (thrice (is.map G.angle)) := by
  have h := e.perm u.rot_inj
  have j := (h.map G.rot).trans h
  have p := triple_map G.angle (G.angle ∘ G.rot) (G.angle ∘ G.rot ∘ G.rot) is
  refine p.trans (List.Perm.append_left _ ?_)
  have m := (h.map G.angle).append (j.map G.angle)
  simpa [List.map_map,Function.comp_def] using m

def payload (G : Cubic I) (frame : I → Frame) (i : I) := (G.read i (frame i)).tally
def angular (G : Cubic I) (l : List I) := (l.map G.leg).map Leg.angle

theorem Correct.face_angles (u : G.Correct) {is : List I} (e : Enumeration is)
    {fs : List (List I)} (prm : fs.flatten.Perm is) :
    (thrice (fs.map G.angular)).flatten.Perm (thrice (is.map G.angle)) := by
  have a := (prm.map G.opp).trans (e.perm u.opp_inj)
  have b := a.map G.angle
  rw [List.map_map,List.map_flatten] at b
  have h : (fs.map G.angular).flatten.Perm (is.map G.angle) := by
    have fn : G.angular = List.map (G.angle ∘ G.opp) := by
      funext l
      rw [angular,List.map_map]
      rfl
    rw [fn]
    exact b
  simp only [thrice,List.flatten_append]
  exact h.append (h.append h)

theorem Correct.traverse (u : G.Correct) {frame : I → Frame}
    (read : ∀ i, (G.read i (frame i)).frame = frame (G.succ i))
    {vs fs} {x y : I} {l : List I} (p : Along G.succ x l y) :
    Track (G.diagram vs fs) (x,true) (frame x) (l.map G.leg)
      (y,true) (frame y) (tally (G.payload frame) l) := by
  induction p with
  | nil => exact .nil _ _
  | @cons i j l p ih =>
    have leg := u.leg_at (vs:=vs) (fs:=fs) i
    have h : Admissible ((G.diagram vs fs).raw ((G.leg i).source (G.diagram vs fs)))
        (G.leg i).groups := by rw [leg.1];exact u.groups i
    have step := Track.step (f := frame i) (b := tally (G.payload frame) l) (l:=l.map G.leg)
      (z := (j,true)) (g := frame j) (G.leg i) h (by
        rw [leg.2.1,u.follow,read];exact ih)
    rw [leg.1,u.follow] at step
    exact step

/-- Count one vertex list per port and take each face three times.
This avoids choosing representatives of the vertex rotations. -/
theorem Correct.assemble (u : G.Correct) {is : List I} (e : Enumeration is)
    {fs : List (List I)} (prm : fs.flatten.Perm is) (cyc : ∀ l ∈ fs, Circuit G.succ l)
    (big : is.length < 6*fs.length) {frame : I → Frame}
    (valid : ∀ i, frame i ∈ frames)
    (read : ∀ i, (G.read i (frame i)).frame = frame (G.succ i))
    (balance : ∀ l ∈ fs, Balanced (tally (G.payload frame) l)) :
    ∃ D : Diagram (I × Bool), Unshortened D := by
  let v (i : I) := (u.vertex_at i).choose
  let vs := is.map v
  let acts := thrice (fs.map G.angular)
  let D := G.diagram vs acts
  have h (i : I) := (u.vertex_at i).choose_spec
  refine ⟨D,⟨⟨fun i => u.raw _ _,?_,?_,fun i => rfl,fun i => u.switch _ _,
    fun i => u.reverse _ _,?_,?_,?_,?_⟩,?_⟩⟩
  · rintro ⟨i,b⟩
    cases b <;> rfl
  · rintro ⟨i,b⟩
    simp [D,diagram,rev,u.twice]
  · intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp (show x ∈ is.map v from hx)
    exact (h i).1 vs acts
  · rintro ⟨i,b⟩
    exact ⟨v i,List.mem_map.mpr ⟨i,e.complete i,rfl⟩,(h i).2.1 b⟩
  · change (vs.flatMap (Star.corners side)).Perm acts.flatten
    unfold vs
    rw [List.flatMap_map]
    have r := u.rings e
    exact (replace_flat is (fun i => (h i).2.2)).trans
      (r.trans (u.face_angles e prm).symm)
  · change vs.length < 2 * acts.length
    simp only [vs,acts,thrice,List.length_map,List.length_append]
    omega
  · intro l hl
    change l ∈ acts at hl
    simp only [acts,thrice,List.mem_append,or_self] at hl
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hl
    obtain ⟨x,p⟩ := (cyc _ hk).closed
    exact ⟨k.map G.leg,by simpa using (cyc _ hk).ne,rfl,_,_,_,
      valid x,u.traverse read p,balance _ hk⟩

end Cubic
end Negami

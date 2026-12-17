import Negami.PortCount
import Negami.Assembly

namespace Negami
set_option autoImplicit false

inductive Spot (A : Type) where
| before (d : A)
| after (d : A)

namespace Rim
variable {A : Type} (Q : Rim A)

def advance : Spot A → Spot A
| .before d => .after d
| .after d => .before (Q.f d)

def state : Spot A → Frame
| .before d => Q.enter d
| .after d => Q.leave d

def stamp : Spot A → Bag
| .before d => Q.weight d
| .after _ => zero

def owner : Spot A → A
| .before d | .after d => d

def atoms (l : List A) : List (Spot A) := l.flatMap fun d => [.before d,.after d]

theorem valid_state (x : Spot A) : Q.state x ∈ frames := by
  cases x with
  | before => exact Q.enter_ok _
  | after => exact Q.leave_ok _

theorem advance_inj : Function.Injective Q.advance := by
  intro x y h
  cases x <;> cases y <;> simp [advance] at h ⊢
  · exact h
  · exact Q.inj_f h

theorem atomic_tally (l : List A) : tally Q.stamp (atoms l) = tally Q.weight l := by
  induction l with
  | nil => rfl
  | cons i t ih =>
    rw [show atoms (i::t) = .before i :: .after i :: atoms t from rfl]
    simp [tally,stamp,ih]

theorem atom_walk {x y : A} {l : List A} (p : Along Q.f x l y) :
    Along Q.advance (.before x) (atoms l) (.before y) := by
  induction p with
  | nil => exact .nil _
  | cons _ ih => exact .cons (.cons ih)

theorem atom_cycle {u : List A} (h : u ∈ Q.faces) : Circuit Q.advance (atoms u) := by
  obtain ⟨i,p⟩ := (Q.closed h).closed
  refine ⟨?_,.before i,Q.atom_walk p⟩
  cases u
  · exact False.elim ((Q.closed h).ne rfl)
  · simp [atoms]

theorem atom_mem {l : List A} {x : Spot A} : x ∈ atoms l ↔ owner x ∈ l := by
  cases x <;> simp [atoms,owner]

theorem atom_nodup {u : List A} (h : u ∈ Q.faces) : (atoms u).Nodup := by
  refine List.pairwise_flatMap.mpr ⟨?_,List.Pairwise.imp ?_ (Q.nodup h)⟩
  · intro d _
    change List.Nodup [Spot.before d, Spot.after d]
    simp
  · intro a b h
    simp
    exact h

theorem atom_balance {l : List A} (h : l ∈ Q.exterior) {x : Spot A}
    (hx : owner x ∈ l) {v : List (Spot A)} (p : Along Q.advance x v x)
    (nonempty : v ≠ []) : Balanced (tally Q.stamp v) := by
  obtain ⟨hl,r⟩ := (Q.in_exterior).mp h
  obtain ⟨t,eq,lap⟩ := (Q.atom_cycle hl).rotate (atom_mem.mpr hx)
  have nd := (Q.atom_nodup hl).perm eq.symm
  have bal : Balanced (tally Q.stamp (x::t)) := by
    rw [tally_perm _ eq,Q.atomic_tally]
    exact Q.nontri_balanced hl r
  exact laps_balanced lap nd (by simp) bal p nonempty

-- An atomic path reconciles its input and output readings. The mask
-- serves the shortened test only and is erased when comparing totals.
structure Trace (positive : Bool) (x y : Spot A) (a b : Reading) : Prop where
  finish : b.frame = Q.state y
  path : ∃ p, (positive = true → p ≠ []) ∧ Along Q.advance x p y ∧
    b.tally.clear = a.tally.clear +. tally Q.stamp p

namespace Trace
variable {Q} {x y z : Spot A} {a b c : Reading} {s t : Bool}

theorem stay (start : a.frame = Q.state x) : Q.Trace false x x a a :=
  ⟨start,[],by simp,.nil _,by simp [tally]⟩

theorem single (step : Q.advance x = y) (atEnd : b.frame = Q.state y)
    (recorded : b.tally.clear = a.tally.clear +. Q.stamp x) :
    Q.Trace true x y a b := by
  subst y
  exact ⟨atEnd,[x],by simp,.cons (.nil _),by simpa [tally] using recorded⟩

theorem trans (u : Q.Trace s x y a b) (v : Q.Trace t y z b c) :
    Q.Trace (s || t) x z a c := by
  obtain ⟨p,hp,wp,ap⟩ := u.path
  obtain ⟨r,hr,wr,ar⟩ := v.path
  refine ⟨v.finish,p++r,?_,wp.append wr,?_⟩
  · intro h e
    obtain ⟨pp,rr⟩ := List.append_eq_nil_iff.mp e
    rcases Bool.or_eq_true _ _ |>.mp h with a|b
    · exact hp a pp
    · exact hr b rr
  · rw [ar,ap,Bag.assoc,tally_append]

theorem relax (u : Q.Trace true x y a b) : Q.Trace false x y a b := by
  obtain ⟨p,_,h,e⟩ := u.path
  exact ⟨u.finish,p,by simp,h,e⟩

end Trace
end Rim

def Reading.adjust (u : Reading) (sw : Bool) : Reading :=
  if sw then {u with frame := u.frame.switched} else u

def Reading.turn (u : Reading) : Turn → Reading
| .skip => u
| .plain => u.corner false false
| .dotted => u.corner false true

namespace Rim
variable {A : Type} (Q : Rim A)

theorem corner_trace (d : A) {u : Reading} (start : u.frame = Q.enter d) :
    Q.Trace true (.before d) (.after d) u (u.corner (Q.bent d) (Q.dot d)) := by
  apply Trace.single rfl
  · simp only [Reading.corner,start,state,leave,advance]
  · change (u.tally +. record u.frame.b (Q.dot d)).clear = u.tally.clear +. Q.weight d
    rw [start,Bag.clear_add,record_clear]
    rfl

theorem crossing_trace (d : A) {u : Reading} (start : u.frame = Q.leave (Q.l d)) :
    Q.Trace true (.after (Q.l d)) (.before (Q.e d)) u (u.adjust (Q.change d)) := by
  apply Trace.single (by simp [advance])
  · simp only [Reading.adjust,state,start]
    split <;> rename_i h <;> simpa [h,start] using Q.cross d
  · cases Q.change d <;> simp [Reading.adjust,stamp]

theorem boundary_trace {d : A} {u : Reading} (hd : Q.T d)
    (start : u.frame = Q.leave (Q.l d)) :
    Q.Trace true (.after (Q.l d)) (.before (Q.e d)) u u := by
  have w := Q.crossing_trace d start
  rw [Q.no_change hd] at w
  exact w

theorem pass_trace {x y : A} {n : Nat} (p : Q.Pass x n y) (h : Q.T x)
    {u : Reading} (start : u.frame = Q.leave (Q.l x)) :
    Q.Trace true (.after (Q.l x)) (.before y) u (Reading.dots n u) := by
  induction p generalizing u with
  | edge => exact Q.boundary_trace h start
  | @step x y n t _ ih =>
    have a := Q.boundary_trace h start
    have b := Q.corner_trace (Q.e x) a.finish
    rw [Q.inside_plain t,Q.inside_dot t] at b
    have c := ih t.2.1 (u:=u.corner false true) (by rw [lr];exact b.finish)
    rw [lr] at c
    exact (a.trans b).trans c

end Rim
end Negami

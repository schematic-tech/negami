import Negami.TurnTrace

namespace Negami.Rim
set_option autoImplicit false
noncomputable section
open scoped Classical
variable {A : Type} (Q : Rim A)

theorem emit (d : A) (h : Q.M d) {u : Reading}
    (entry : u.frame = Q.state (Q.source (.edge d h))) :
    Q.Trace false (Q.source (.edge d h)) (.after (Q.l d)) u (u.markEnd (Q.mark d true)) := by
  by_cases t : Q.E (Q.h d)
  · simp only [source,mark,t,↓reduceIte,end_corner] at entry ⊢
    have k := Q.shared_plain t.1
    rw [rh] at k
    have p := Q.corner_trace (Q.l d) entry
    rw [k] at p
    exact p.relax
  · simp only [source,mark,t,↓reduceIte] at entry ⊢
    exact .stay entry

theorem receive (d : A) (h : Q.M d) {u : Reading} (entry : u.frame = Q.enter d) :
    Q.Trace false (.before d) (Q.arrival (.edge d h)) u (u.markEnd (Q.mark d false)) := by
  by_cases t : Q.E (Q.h d)
  · simp only [arrival,mark,t,↓reduceIte,Bool.false_eq_true,end_corner]
    have k := Q.shared_opp t.1
    rw [hh] at k
    have p := Q.corner_trace d entry
    rw [k] at p
    exact p.relax
  · simp only [arrival,mark,t,↓reduceIte]
    exact .stay entry

def init (Q : Rim A) (i : Q.Pin) : Reading := ⟨Q.state (Q.source i),zero⟩

theorem edge_trace (d : A) (h : Q.M d) :
    let i : Q.Pin := .edge d h
    Q.Trace true (Q.source i) (Q.arrival (Q.opp i))
      (Q.init i) ((Q.raw i true).read (Q.init i).frame) := by
  have a := Q.emit d h (u:=Q.init (.edge d h)) rfl
  have b := Q.crossing_trace d a.finish
  have c := Q.receive (Q.e d) ((Q.ordinary_e _).mpr h) b.finish
  simp only [raw,edge_read]
  exact (a.trans b).trans c

theorem short_trace (d : A) (h : Q.C d) :
    let i : Q.Pin := .short d h
    Q.Trace true (Q.source i) (Q.arrival (Q.opp i))
      (Q.init i) ((Q.raw i true).read (Q.init i).frame) := by
  have a := Q.corner_trace (Q.r d) (u:=Q.init (.short d h)) rfl
  simp only [raw,short_read _ _ _ _ _ (Q.short_type d),opp,arrival,lh]
  exact a

theorem path_trace (s : Q.End) :
    let i : Q.Pin := .path s
    Q.Trace true (Q.source i) (Q.arrival (Q.opp i)) (Q.init i)
      (readLong (Q.raw i true) (Q.groups i) .skip (Q.init i).frame) := by
  let i : Q.Pin := .path s
  have a := Q.pass_trace (Q.link s).1 (Q.outer_boundary s).1 (u:=Q.init i) rfl
  have eq := path_read (Q.forward s) (Q.forward (Q.far s)) (Q.length s) (Q.init i).frame
  obtain ⟨p,hp,t,r⟩ := a.path
  refine ⟨(congrArg Reading.frame eq).trans a.finish,p,hp,t,?_⟩
  have e := congrArg (fun u : Reading => u.tally.clear) eq
  simp only [Reading.clean,Bag.clear_clear] at e
  exact e.trans r

def baseFrame (i : Q.Pin) : Frame := Q.state (Q.source i)

-- Project one entire cubic step to a nonempty atomic walk.
theorem projection (i : Q.Pin) :
    Q.Trace true (Q.source i) (Q.source (Q.system.succ i)) (Q.init i)
      (Q.system.read i (Q.baseFrame i)) := by
  cases i with
  | short d w =>
    have t := Q.short_trace d w
    have p := Q.turn_trace (Q.opp (.short d w)) t.finish
    rw [Cubic.read,show Q.system.groups (.short d w) = 0 from rfl,read_zero]
    exact t.trans p
  | edge d w =>
    have t := Q.edge_trace d w
    have p := Q.turn_trace (Q.opp (.edge d w)) t.finish
    rw [Cubic.read,show Q.system.groups (.edge d w) = 0 from rfl,read_zero]
    exact t.trans p
  | path s =>
    have t := Q.path_trace s
    have p := Q.turn_trace (Q.opp (.path s)) t.finish
    exact t.trans p

theorem frame_step (i : Q.Pin) :
    (Q.system.read i (Q.baseFrame i)).frame = Q.baseFrame (Q.system.succ i) :=
  (Q.projection i).finish

theorem projected_walk {x y : Q.Pin} {l : List Q.Pin} (p : Along Q.system.succ x l y) :
    ∃ w, (l ≠ [] → w ≠ []) ∧ Along Q.advance (Q.source x) w (Q.source y) ∧
      (tally (Q.system.payload Q.baseFrame) l).clear = tally Q.stamp w := by
  induction p with
  | nil => exact ⟨[],fun h => False.elim (h rfl),.nil _,rfl⟩
  | @cons i j l _ ih =>
    obtain ⟨a,ha,t,h⟩ := (Q.projection i).path
    obtain ⟨b,_,r,e⟩ := ih
    refine ⟨a++b,(fun _ eq => ha rfl (List.append_eq_nil_iff.mp eq).1),t.append r,?_⟩
    have u : (Q.system.payload Q.baseFrame i).clear = tally Q.stamp a := by
      simpa only [Cubic.payload,init,Bag.clear_zero,Bag.zero_add] using h
    rw [tally,Bag.clear_add,u,e,tally_append]

theorem owner_step {u : List A} (hu : u ∈ Q.faces) (i : Q.Pin)
    (hi : owner (Q.source i) ∈ u) : owner (Q.source (Q.system.succ i)) ∈ u := by
  obtain ⟨_,_,w,_⟩ := (Q.projection i).path
  exact atom_mem.mp (w.stays (P:=fun x => x ∈ atoms u) (atom_mem.mpr hi)
    (fun _ h => (Q.atom_cycle hu).next h)).1

theorem projected_face {l : List Q.Pin} (t : Circuit Q.system.succ l) :
    Balanced (tally (Q.system.payload Q.baseFrame) l) := by
  obtain ⟨i,p⟩ := t.closed
  obtain ⟨a,ha,w,e⟩ := Q.projected_walk p
  obtain ⟨u,hu,h⟩ := Q.containing (owner (Q.source i))
  have k : u ∈ Q.exterior :=
    Q.in_exterior.mpr ⟨hu,mt (Q.triangle_size hu h).mpr (Q.source_free i)⟩
  apply Balanced.clear
  rw [e]
  exact Q.atom_balance k h w (ha t.ne)

end
end Negami.Rim

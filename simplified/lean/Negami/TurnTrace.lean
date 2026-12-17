import Negami.Encoding

namespace Negami.Rim
set_option autoImplicit false
noncomputable section
open scoped Classical
variable {A : Type} (Q : Rim A)

-- Place each departure and arrival in the sequence of corners and
-- edge crossings of the original map.
def source : Q.Pin → Spot A
| .short c _ => .before (Q.r c)
| .edge d _ => if Q.E (Q.h d) then .before (Q.l d) else .after (Q.l d)
| .path s => .after (Q.l (Q.outer s))

def arrival : Q.Pin → Spot A
| .short c _ => .after (Q.l c)
| .edge d _ => if Q.E (Q.h d) then .after d else .before d
| .path s => .before (Q.inner s)

theorem source_free (i : Q.Pin) : ¬Q.T (owner (Q.source i)) := by
  cases i with
  | short d w => exact w.2.1
  | edge d w => simp only [source];split <;> exact w.2
  | path s => exact (Q.outer_boundary s).2

@[simp] theorem source_spur (s : Q.End) : Q.source (Q.spur s) = .before (Q.r (Q.tip s)) := rfl
@[simp] theorem source_spoke (s : Q.End) : Q.source (Q.spoke s) = .before (Q.r s.val) := by
  simp [source,spoke,s.property]
@[simp] theorem arrival_spur (s : Q.End) : Q.arrival (Q.spur s) = .after (Q.l (Q.tip s)) := rfl
@[simp] theorem arrival_spoke (s : Q.End) : Q.arrival (Q.spoke s) = .after (Q.h s.val) := by
  simp [arrival,spoke,s.property]

theorem source_path (s : Q.End) : Q.source (.path s) = .after (Q.l (Q.outer s)) := rfl

theorem terminal_tip (s : Q.End) {u : Reading} (h : u.frame = Q.state (Q.arrival (Q.spur s))) :
    Q.Trace false (Q.arrival (Q.spur s)) (Q.source (Q.tipSector s).out)
      u (u.turn (Q.tipSector s).turn) := by
  cases a : Q.forward s
  · simp only [tipSector,a,Bool.false_eq_true,↓reduceIte,source_path,outer]
    exact .stay h
  · simp only [tipSector,a,↓reduceIte,source_spoke]
    exact (Q.pass_trace (Q.short_forward a) (Q.is_tip s).1 h).relax

theorem terminal_end (s : Q.End) {u : Reading} (h : u.frame = Q.state (Q.arrival (Q.spoke s))) :
    Q.Trace false (Q.arrival (Q.spoke s)) (Q.source (Q.endSector s).out)
      u (u.turn (Q.endSector s).turn) := by
  cases a : Q.forward s
  · simp only [endSector,a,Bool.false_eq_true,↓reduceIte,source_spur,arrival_spoke] at h ⊢
    have t := Q.pass_trace (Q.short_back a) s.property.1.2 (u:=u) (by rw [ll];exact h)
    rw [ll] at t
    exact t.relax
  · simp only [endSector,a,↓reduceIte,source_path,outer,ll,arrival_spoke] at h ⊢
    exact .stay h

theorem path_turn (s : Q.End) {u : Reading} (h : u.frame = Q.state (Q.arrival (.path s))) :
    Q.Trace false (Q.arrival (.path s)) (Q.source (Q.pathSector s).out)
      u (u.turn (Q.pathSector s).turn) := by
  cases a : Q.forward s <;>
    simp only [pathSector,a,Bool.false_eq_true,↓reduceIte,source_spur,source_spoke,
      arrival,inner] at h ⊢ <;> exact .stay h

theorem short_turn {d : A} {v : Sector Q.Pin} (p : Q.ShortSector d v)
    {u : Reading} (h : u.frame = Q.leave (Q.l d)) :
    Q.Trace false (.after (Q.l d)) (Q.source v.out) u (u.turn v.turn) := by
  cases p with
  | split w =>
    have k : ¬Q.E (Q.h d) := fun t => Q.no_first_last ⟨_,t⟩ (by simp [w])
    simp only [source,k,↓reduceIte]
    exact .stay h
  | endTip s => exact Q.terminal_tip s h
  | group t =>
    simp only [source,turn_dots t.count]
    exact (Q.pass_trace t.ab t.one.1.1 h).relax

theorem edge_turn {d : A} {v : Sector Q.Pin} (p : Q.EdgeSector d v)
    (w : Q.M d) {u : Reading} (h : u.frame = Q.state (Q.arrival (.edge d w))) :
    Q.Trace false (Q.arrival (.edge d w)) (Q.source v.out) u (u.turn v.turn) := by
  cases p with
  | first x =>
    have k : ¬Q.E (Q.h d) := fun t => Q.no_first_last ⟨_,t⟩ (by simp [x])
    have m : ¬Q.E (Q.l d) := fun t => x.1.1 t.1.1
    simp only [source,arrival,k,hr,m,↓reduceIte,lr,turn_mm] at h ⊢
    have a := Q.corner_trace d h
    rw [Q.chosen_plain x.1] at a
    exact a.relax
  | @second i x =>
    have m : ¬Q.E (Q.l i) := fun t => x.1.1 t.1.1
    simp only [arrival,source,hr,m,↓reduceIte] at h ⊢
    exact .stay h
  | last s => exact Q.terminal_end s h

theorem turn_trace (i : Q.Pin) {u : Reading} (h : u.frame = Q.state (Q.arrival i)) :
    Q.Trace false (Q.arrival i) (Q.source (Q.system.rot i))
      u (u.turn (Q.system.turn i)) := by
  cases i with
  | short d w => exact Q.short_turn (Q.short_total w).choose_spec h
  | edge d w => exact Q.edge_turn (Q.edge_total w).choose_spec w h
  | path s => exact Q.path_turn s h

end
end Negami.Rim

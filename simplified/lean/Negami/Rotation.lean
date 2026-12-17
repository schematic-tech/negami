import Negami.Links
import Negami.Cubic

namespace Negami.Rim
set_option autoImplicit false
noncomputable section
variable {A : Type} (Q : Rim A)

def spoke (s : Q.End) : Q.Pin := .edge (Q.h s.val) (Q.end_M s.property)
def spur (s : Q.End) : Q.Pin := .short (Q.tip s) (Q.chosen_tip (Q.is_tip s))

def tipSector (s : Q.End) : Sector Q.Pin :=
  ⟨if Q.forward s then Q.spoke s else .path s, .skip,Q.forward s⟩
def endSector (s : Q.End) : Sector Q.Pin :=
  ⟨if Q.forward s then .path s else Q.spur s, .skip,Q.forward s⟩
def pathSector (s : Q.End) : Sector Q.Pin :=
  ⟨if Q.forward s then Q.spur s else Q.spoke s, .skip,Q.forward s⟩

def interiorTurn (n : Nat) := if n = 0 then Turn.skip else Turn.dotted
def mmTurn (b : Bool) := if b then Turn.dotted else Turn.plain

inductive ShortSector : A → Sector Q.Pin → Prop where
| split {d : A} (h : Q.U d) :
    ShortSector d ⟨.edge d (Q.mm_left h),.skip,true⟩
| endTip (s : Q.End) : ShortSector (Q.tip s) (Q.tipSector s)
| group {a b c : A} {n : Nat} (h : Q.Triple a b c n) :
    ShortSector a ⟨.short b (Q.chosen_tip h.two.1),interiorTurn n,true⟩

inductive EdgeSector : A → Sector Q.Pin → Prop where
| first {d : A} (h : Q.U d) :
    EdgeSector d ⟨.edge (Q.r d) (Q.mm_right h),mmTurn (Q.dot d),true⟩
| second {d : A} (h : Q.U d) :
    EdgeSector (Q.r d) ⟨.short d h.1,.skip,true⟩
| last (s : Q.End) : EdgeSector (Q.h s.val) (Q.endSector s)

theorem short_total {d : A} (w : Q.C d) : ∃ z, Q.ShortSector d z := by
  rcases Q.chosen_cases w with h|h
  · rcases Q.tip_classification h with ⟨s,rfl⟩|⟨_,_,_,v⟩
    · exact ⟨_,.endTip s⟩
    · exact ⟨_,.group v⟩
  · exact ⟨_,.split h⟩

theorem short_unique {d : A} {u v : Sector Q.Pin} (x : Q.ShortSector d u)
    (y : Q.ShortSector d v) : u = v := by
  cases x with
  | split p =>
    cases y with
    | split => rfl
    | endTip s => exact False.elim (p.2 (Q.is_tip s).1)
    | group t => exact False.elim (p.2 t.one.1.1)
  | endTip s =>
    generalize eq : Q.tip s = i at y
    cases y with
    | split p => exact False.elim (p.2 (eq ▸ (Q.is_tip s).1))
    | endTip t => rw [Q.tip_inj eq]
    | group t => exact False.elim (t.one.2 s eq.symm)
  | @group a b c n p =>
    cases y with
    | split v => exact False.elim (v.2 p.one.1.1)
    | endTip s => exact False.elim (p.one.2 s rfl)
    | @group _ j k m t =>
      obtain ⟨eq,e⟩ := p.ab.finish t.ab (Q.tip_in p.two.1) (Q.tip_in t.two.1)
      have := Q.inj_r eq
      subst j m
      rfl

theorem edge_total {d : A} (w : Q.M d) : ∃ z, Q.EdgeSector d z := by
  rcases Q.m_cases w with h|h|h
  · exact ⟨_,.first h⟩
  · have e := EdgeSector.second h
    rw [rl] at e
    exact ⟨_,e⟩
  · have e := EdgeSector.last (Q:=Q) ⟨_,h⟩
    simp only [hh] at e
    exact ⟨_,e⟩

theorem no_first_second {d : A} (h : Q.U d) (p : Q.U (Q.r d)) : False :=
  Q.pair_exclusive p.1 (by rw [lr];exact h.1)

theorem no_first_last (s : Q.End) (h : Q.U (Q.h s.val)) : False :=
  h.1.2.1 s.property.1.2

theorem no_second_last {d : A} (s : Q.End) (h : Q.U d) (eq : Q.r d = Q.h s.val) : False := by
  have e : d = Q.r s.val := by simpa using congrArg Q.l eq
  subst d
  exact h.1.1 (by rw [lr];exact s.property.1.1)

theorem edge_unique {d : A} {u v : Sector Q.Pin} (x : Q.EdgeSector d u)
    (y : Q.EdgeSector d v) : u = v := by
  cases x with
  | first p =>
    cases y with
    | first => rfl
    | second h => exact False.elim (Q.no_first_second h p)
    | last s => exact False.elim (Q.no_first_last s p)
  | @second j p =>
    generalize eq : Q.r j = i at y
    cases y with
    | first h => exact False.elim (Q.no_first_second p (eq.symm ▸ h))
    | @second k h =>
      have := Q.inj_r eq
      subst k
      rfl
    | last s => exact False.elim (Q.no_second_last s p eq)
  | last s =>
    generalize eq : Q.h s.val = i at y
    cases y with
    | first h => exact False.elim (Q.no_first_last s (eq.symm ▸ h))
    | second p => exact False.elim (Q.no_second_last s p eq.symm)
    | last t => rw [show s = t from Subtype.ext (Q.inj_h eq)]

def around : Q.Pin → Sector Q.Pin
| .short _ p => (Q.short_total p).choose
| .edge _ p => (Q.edge_total p).choose
| .path s => Q.pathSector s

theorem short_eq {d : A} (w : Q.C d) {v : Sector Q.Pin} (h : Q.ShortSector d v) :
    Q.around (.short d w) = v := Q.short_unique (Q.short_total w).choose_spec h

theorem edge_eq {d : A} (w : Q.M d) {v : Sector Q.Pin} (h : Q.EdgeSector d v) :
    Q.around (.edge d w) = v := Q.edge_unique (Q.edge_total w).choose_spec h

theorem spur_eq (s : Q.End) : Q.around (Q.spur s) = Q.tipSector s :=
  Q.short_eq _ (.endTip s)
theorem spoke_eq (s : Q.End) : Q.around (Q.spoke s) = Q.endSector s :=
  Q.edge_eq _ (.last s)

def system : Cubic Q.Pin := ⟨Q.raw,Q.opp,Q.around,Q.groups⟩

end
end Negami.Rim

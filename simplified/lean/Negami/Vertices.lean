import Negami.Rotation

namespace Negami.Rim
set_option autoImplicit false
noncomputable section
variable {A : Type} (Q : Rim A)

def mmShape (dot : Bool) : Shape :=
  ⟨if dot then .d else .l,.m,.m,.skip,.skip,mmTurn dot⟩

def pathShape : Shape := ⟨.y,.e,.p,.skip,.skip,.skip⟩
def tripleShape (n : Nat) : Shape :=
  ⟨.y,.y,.y,interiorTurn n,interiorTurn n,interiorTurn n⟩

theorem y_port {a : A} (t : Q.Y a) : Q.shortPort a = .y := by simp [shortPort,t.1]

theorem mark_left {a : A} (u : Q.U a) (b : Bool) : Q.mark a b = 0 := by
  have z : ¬ Q.E (Q.h a) := fun h => u.1.2.1 (by simpa using h.1.2)
  simp [mark,z]

theorem mark_right {a : A} (u : Q.U a) (b : Bool) : Q.mark (Q.r a) b = 0 := by
  have z : ¬Q.E (Q.l a) := fun h => u.1.1 h.1.1
  simp [mark,z]

theorem mark_end (s : Q.End) (b : Bool) :
    Q.mark (Q.h s.val) b =
      1 + (if b then Q.dot (Q.r s.val) else Q.dot (Q.h s.val)).toNat := by
  simp [mark,s.property]

theorem mm_vertex {a : A} (u : Q.U a) {i : Q.Pin}
    (h : i ∈ [.short a u.1,.edge a (Q.mm_left u),.edge (Q.r a) (Q.mm_right u)]) :
    Q.system.Covered i := by
  refine ⟨mmShape (Q.dot a),_,_,_,true,⟨?_,?_,?_⟩,h⟩
  · cases Q.dot a <;> (apply Array.mem_def.mpr; decide)
  · simp [system,raw,shortLink,mLink,mPort,Q.mark_left u,Q.mark_right u,
      shortPort,u.2,mmShape]
  · simp only [system,↓reduceIte]
    exact ⟨Q.short_eq _ (.split u),Q.edge_eq _ (.first u),Q.edge_eq _ (.second u)⟩

theorem path_vertex (s : Q.End) {i : Q.Pin}
    (h : i ∈ [Q.spur s,Q.spoke s,.path s]) : Q.system.Covered i := by
  refine ⟨pathShape,_,_,_,Q.forward s,⟨by (apply Array.mem_def.mpr; decide),?_,?_⟩,h⟩
  · simp [pathShape,system,spur,spoke,raw,shortLink,mLink,pathLink,pPort,mPort,
      Q.mark_end,Q.y_port (Q.is_tip s)]
  · simp only [system,Q.spur_eq,Q.spoke_eq]
    simp only [around]
    cases e : Q.forward s <;> simp [tipSector,endSector,pathSector,pathShape,e]

theorem y_vertex {a b c : A} {n : Nat} (w : Q.Triple a b c n) :
    Q.system.Covered (.short a (Q.chosen_tip w.one.1)) := by
  refine ⟨tripleShape n,.short a (Q.chosen_tip w.one.1),
    .short b (Q.chosen_tip w.two.1),.short c (Q.chosen_tip w.three.1),true,⟨?_,?_,?_⟩,by simp⟩
  · rcases w.count with rfl|rfl <;> (apply Array.mem_def.mpr; decide)
  · simp [system,raw,shortLink,tripleShape,Q.y_port w.one.1,Q.y_port w.two.1,Q.y_port w.three.1]
  · simp only [system,↓reduceIte]
    exact ⟨Q.short_eq _ (.group w),Q.short_eq _ (.group w.rotate),
      Q.short_eq _ (.group w.rotate.rotate)⟩

theorem cover (i : Q.Pin) : Q.system.Covered i := by
  cases i with
  | short d w =>
    rcases Q.chosen_cases w with y|u
    · rcases Q.tip_classification y with ⟨s,rfl⟩|⟨_,_,_,j⟩
      · exact Q.path_vertex s (List.mem_cons.mpr (.inl rfl))
      · exact Q.y_vertex j
    · exact Q.mm_vertex u (by simp)
  | edge d w =>
    rcases Q.m_cases w with u|u|e
    · exact Q.mm_vertex u (by simp)
    · exact Q.mm_vertex u (by simp)
    · exact Q.path_vertex ⟨_,e⟩ (by simp [spoke])
  | path s => exact Q.path_vertex s (by simp)

theorem correct : Q.system.Correct :=
  ⟨Q.valid_raw,Q.raw_other,Q.raw_reverse,Q.opp_twice,Q.groups_ok,Q.cover⟩

end
end Negami.Rim

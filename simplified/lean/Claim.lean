import Negami

namespace Negami

def assignment : String := include_str "assignment.txt"

theorem calculation : verify assignment = true := by native_decide

/-- Theorem 1.3. No spherical cover of the octahedron admits a
balanced choice of one corner at each vertex. -/
theorem no_balanced_rim {A : Type} (Q : Rim A) : False :=
  exclude_rim assignment calculation Q

/-- Theorem 1.2. The octahedral graph with one additional universal
vertex has no finite planar cover. -/
theorem no_planar_cover : ¬ octahedronWithApex.HasPlanarCover :=
  exclude_apex assignment calculation

#print axioms exclude_rim
#print axioms exclude_apex
#print axioms no_balanced_rim
#print axioms no_planar_cover

end Negami

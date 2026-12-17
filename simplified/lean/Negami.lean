import Negami.Graphs
import Negami.Check
import Negami.Reduction

namespace Negami

theorem unbounded (src : String) (ok : verify src = true) {X : Type} (D : Diagram X) :
    ¬ Unshortened D := fun h => sound src ok D h.reduce

/-- A verified assignment rules out a balanced spherical rotation
system locally covering the six labels of the octahedron. -/
theorem exclude_rim (src : String) (ok : verify src = true) {A : Type} (Q : Rim A) : False := by
  obtain ⟨D,h⟩ := Q.reduce
  exact unbounded src ok D h

/-- The obstruction in Theorem 1.2, for finite simple graphs and
planarity expressed by rotations and Euler's formula. -/
theorem exclude_apex (src : String) (ok : verify src = true) :
    ¬ octahedronWithApex.HasPlanarCover := by
  intro h
  obtain ⟨_,⟨G⟩⟩ := to_apex h
  obtain ⟨Q⟩ := G.deletion
  exact exclude_rim src ok Q

end Negami

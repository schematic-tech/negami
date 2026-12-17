import Negami.RimFlux
import Negami.Rim

namespace Negami
set_option autoImplicit false
namespace Apex
variable {A : Type} (G : Apex A)

/-- Removing all spokes gives a possibly disconnected rim system
with one dot per vertex and equal counts on every facial orbit. -/
theorem deletion : Nonempty (Rim G.Dart) := by
  obtain ⟨xs,e,_⟩ := G.finite.select G.live
  obtain ⟨fs,p,h,count⟩ := e.orbits G.step_inj
  have all : Enumeration fs.flatten :=
    ⟨e.nd.perm p.symm,fun i => p.mem_iff.mpr (e.complete i)⟩
  refine ⟨⟨G.rot,G.rev,G.label,G.dot,fs,all,h,?_,fun i => (G.local_order i).1,
    G.rev_rev,G.label_rot,fun i => i.property.1,fun i => G.parts i.val,?_,?_,
    fun i => (G.local_order i).2.1,?_⟩⟩
  · rw [p.length_eq,← count]
    exact G.rim_bound e
  · intro i eq
    exact (List.nodup_cons.mp (G.local_order i).2.2).1 (List.mem_cons.mpr (.inl eq))
  · intro i eq
    exact (List.nodup_cons.mp (G.local_order i).2.2).1
      (List.mem_cons_of_mem _ (List.mem_cons.mpr (.inl eq)))
  · intro l hl _ hi _ hj
    exact G.balanced (h l hl) ((List.pairwise_flatten.mp all.nd).1 _ hl) hi hj

end Apex
end Negami

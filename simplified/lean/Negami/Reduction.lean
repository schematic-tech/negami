import Negami.Projection

namespace Negami
set_option autoImplicit false

theorem same_block {A : Type} {ls : List (List A)} (h : ls.flatten.Nodup)
    {x y : List A} (a : x ∈ ls) (b : y ∈ ls) {i : A} (u : i ∈ x) (v : i ∈ y) :
    x = y := by
  induction ls with
  | nil => contradiction
  | cons l r ih =>
    rw [List.flatten_cons,List.nodup_append] at h
    rcases List.mem_cons.mp a with rfl|ax <;> rcases List.mem_cons.mp b with rfl|by'
    · rfl
    · exact False.elim (h.2.2 _ u _ (List.mem_flatten.mpr ⟨_,by',v⟩) rfl)
    · exact False.elim (h.2.2 _ v _ (List.mem_flatten.mpr ⟨_,ax,u⟩) rfl)
    · exact ih h.2.1 ax by'

namespace Rim
variable {A : Type} (Q : Rim A)

theorem interior_step {d : A} (k : Q.R d) : Q.enter (Q.f d) = (Q.enter d).straight := by
  have h := Q.cross (Q.r d)
  rw [Q.no_change k.2.1,lr] at h
  simpa [f,leave,Q.inside_plain k] using h.symm

def avoids (f : Frame) (x : Nat) := f.a ≠ x ∧ f.b ≠ x ∧ f.c ≠ x

theorem not_all_interior {u : List A} (h : u ∈ Q.faces) : ∃ i ∈ u, ¬Q.R i := by
  apply Classical.byContradiction
  intro bad
  have all (i : A) (hi : i ∈ u) : Q.R i :=
    Classical.byContradiction (fun e => bad ⟨i,hi,e⟩)
  obtain ⟨d,hd⟩ := List.exists_mem_of_ne_nil u (Q.closed h).ne
  let z := opposite (Q.lab d)
  have main : avoids (Q.enter d) z := by
    have k := mem_frames_iff.mp (Q.enter_ok d)
    have e : z / 2 = (Q.enter d).b / 2 := (opposed (Q.small d)).2
    exact ⟨fun eq => k.2.2.2.1 (by rw [eq,e]),Ne.symm (different_opp (Q.small d)),
      fun eq => k.2.2.2.2.1 (by rw [eq,e])⟩
  have step (i : A) (k : i ∈ u ∧ avoids (Q.enter i) z) :
      Q.f i ∈ u ∧ avoids (Q.enter (Q.f i)) z := by
    rw [Q.interior_step (all i k.1)]
    exact ⟨(Q.closed h).next k.1,k.2.2.1,k.2.2.2,k.2.1⟩
  have avoid := (Q.closed h).all_from hd (P:=fun i => i ∈ u ∧ avoids (Q.enter i) z)
    ⟨hd,main⟩ step
  have small : z < 6 := (opposed (Q.small d)).1
  have pos := Q.marked h hd (Q.inside_dot (all d hd)) z small
  rw [Q.occurrences _ _ small] at pos
  obtain ⟨i,hi,v⟩ := List.countP_pos_iff.mp pos
  exact (avoid i hi).2.2.1 (by simp at v;exact v.2)

theorem departures {u : List A} (h : u ∈ Q.exterior) :
    ∃ i, owner (Q.source i) ∈ u := by
  obtain ⟨hu,e⟩ := Q.in_exterior.mp h
  obtain ⟨d,hd,n⟩ := Q.not_all_interior hu
  have t : ¬Q.T d := mt (Q.triangle_size hu hd).mp e
  rcases Q.exterior_cases t with p|p|p|p|p
  · refine ⟨.edge (Q.r d) (Q.mm_right p),?_⟩
    simp only [source,lr]
    split <;> exact hd
  · refine ⟨.short (Q.l d) p,?_⟩
    simp only [source,rl]
    exact hd
  · have m : Q.M d := by simpa using Q.end_M p
    have prev : Q.l (Q.e d) ∈ u := (Q.closed hu).prev Q.inj_f (Q.nodup hu) (by simp [hd])
    refine ⟨.edge (Q.e d) ((Q.ordinary_e _).mpr m),?_⟩
    simp only [source]
    split <;> exact prev
  · refine ⟨Q.spoke ⟨_,p⟩,?_⟩
    simp only [source_spoke,rl]
    exact hd
  · contradiction

theorem exterior_nodup : Q.exterior.Nodup := by
  have h : Q.faces.Nodup := by
    have k := (List.pairwise_flatten.mp Q.finite.nd).2
    refine List.Pairwise.imp_of_mem ?_ k
    intro a b ha _ sep eq
    subst b
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil a (Q.closed ha).ne
    exact sep x hx x hx rfl
  exact List.Pairwise.filter _ h

-- Each nontriangular face is hit. Surjectivity suffices even if
-- some projected walk goes around its original face more than once.
theorem many {fs : List (List Q.Pin)} (cover : Enumeration fs.flatten)
    (walks : ∀ t ∈ fs, Circuit Q.system.succ t) : Q.exterior.length ≤ fs.length := by
  classical
  let key (l : List Q.Pin) := if h : l ≠ [] then
    (Q.containing (owner (Q.source (l.head h)))).choose else []
  suffices inc : ∀ u ∈ Q.exterior, u ∈ fs.map key by
    simpa using nodup_le Q.exterior_nodup inc
  intro u h
  obtain ⟨x,hx⟩ := Q.departures h
  obtain ⟨l,hl,k⟩ := List.mem_flatten.mp (cover.complete x)
  have p := walks _ hl
  have hu := (Q.in_exterior.mp h).1
  have sub := p.all_from k (P:=fun i => owner (Q.source i) ∈ u) hx (Q.owner_step hu)
  apply List.mem_map.mpr
  refine ⟨l,hl,?_⟩
  unfold key
  rw [dite_eq_left p.ne]
  have good := (Q.containing (owner (Q.source (l.head p.ne)))).choose_spec
  exact same_block Q.finite.nd good.1 hu good.2 (sub _ (List.head_mem p.ne))

theorem reduce : ∃ D : Diagram (Q.Pin × Bool), Unshortened D := by
  obtain ⟨ps,all,number⟩ := Q.budget
  obtain ⟨fs,p,c⟩ := circuits Q.correct.succ_inj all.nd (fun _ _ => all.complete _)
  have n := Q.many (fs:=fs)
    ⟨all.nd.perm p.symm,fun i => p.mem_iff.mpr (all.complete i)⟩ c
  exact Q.correct.assemble all p c (by omega)
    (frame:=Q.baseFrame) (fun _ => Q.valid_state _) Q.frame_step
    (fun _ h => Q.projected_face (c _ h))

end Rim
end Negami

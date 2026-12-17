import Negami.Unbounded
import Negami.Cycles

namespace Negami
set_option autoImplicit false

/-- A port, followed around its vertex in the direction induced by the
surface, determines a turn and an outgoing port. The sign records whether
this direction agrees with the order used for the shape. -/
structure Sector (I : Type) where
  out : I
  turn : Turn
  sign : Bool

structure Cubic (I : Type) where
  raw : I → Bool → Link
  opp : I → I
  sector : I → Sector I
  groups : I → Nat

namespace Cubic
variable {I : Type} (G : Cubic I)

def rot (i : I) := (G.sector i).out
def sign (i : I) := (G.sector i).sign
def turn (i : I) := (G.sector i).turn
def succ (i : I) := G.rot (G.opp i)
def read (i : I) := readLong (G.raw i true) (G.groups i) (G.turn (G.opp i))

structure Local (h : Shape) (a b c : I) (pos : Bool) : Prop where
  shape : h ∈ shapes
  ports : (G.raw a pos).src = h.a ∧ (G.raw b pos).src = h.b ∧ (G.raw c pos).src = h.c
  order : if pos then
      G.sector a = ⟨b,h.v,true⟩ ∧ G.sector b = ⟨c,h.w,true⟩ ∧ G.sector c = ⟨a,h.u,true⟩
    else
      G.sector a = ⟨c,h.u,false⟩ ∧ G.sector b = ⟨a,h.v,false⟩ ∧ G.sector c = ⟨b,h.w,false⟩

def Covered (i : I) := ∃ h a b c pos, G.Local h a b c pos ∧ i ∈ [a,b,c]

structure Correct : Prop where
  raw : ∀ i b, G.raw i b ∈ rawLinks
  switch : ∀ i b, G.raw i (!b) = (G.raw i b).other
  reverse : ∀ i b, G.raw (G.opp i) (!b) = (G.raw i b).reverse
  twice : ∀ i, G.opp (G.opp i) = i
  groups : ∀ i, Admissible (G.raw i true) (G.groups i)
  stars : ∀ i, G.Covered i

def side (x : I × Bool) := (x.1,!x.2)
def rev (x : I × Bool) := (G.opp x.1,!x.2)
def mate (x : I × Bool) :=
  if x.2 then
    let y := G.rot (G.rot x.1)
    (G.turn y,(y,false))
  else (G.turn x.1,(G.rot x.1,true))

def plain (i : I) : Angle (I × Bool) :=
  ⟨G.turn i,(i,false),(G.rot i,true)⟩

def angle (i : I) := (G.plain i).orient (!G.sign i)

def leg (i : I) : Leg (I × Bool) :=
  ⟨G.angle (G.opp i), !G.sign (G.opp i), G.groups i⟩

def diagram (vs : List (Star (I × Bool))) (fs : List (List (Angle (I × Bool)))) :
    Diagram (I × Bool) :=
  ⟨fun x => G.raw x.1 x.2,side,G.rev,G.mate,vs,fs⟩

def vertex (h : Shape) (a b c : I) (p : Bool) : Star (I × Bool) :=
  ⟨h,(a,p),(b,p),(c,p)⟩

def ring (i : I) := [G.angle i,G.angle (G.rot i),G.angle (G.rot (G.rot i))]

variable {G} {h : Shape} {a b c : I} {p : Bool}

theorem Local.fits (u : G.Local h a b c p) {vs fs} :
    Fits (G.diagram vs fs) (vertex h a b c p) := by
  refine ⟨u.shape,u.ports.1,u.ports.2.1,u.ports.2.2,?_,?_,?_,?_,?_,?_⟩ <;>
    have k := u.order <;> cases p <;> simp only [Bool.false_eq_true,↓reduceIte] at k <;>
    simp [diagram,mate,vertex,side,rot,turn,k]

theorem Local.pattern (u : G.Local h a b c p) {i : I} (hi : i ∈ [a,b,c]) :
    G.rot (G.rot (G.rot i)) = i ∧
    ((vertex h a b c p).corners side).Perm (G.ring i) := by
  have k := u.order
  have left : (vertex h a b c p).corners side =
      if p then [G.angle c,G.angle a,G.angle b] else [G.angle a,G.angle b,G.angle c] := by
    cases p <;> simp only [Bool.false_eq_true,↓reduceIte] at k <;>
      simp [Star.corners,vertex,side,angle,Angle.orient,Angle.swap,plain,sign,turn,rot,k]
  rw [left]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl <;> cases p <;>
    simp only [Bool.false_eq_true,↓reduceIte] at k <;>
    simp only [Bool.false_eq_true,↓reduceIte,ring,rot,k,true_and]
  all_goals first
    | exact .refl _
    | exact .swap _ _ _
    | exact .cons _ (.swap _ _ _)
    | exact List.perm_append_comm (l₁:=[_]) (l₂:=[_,_])
    | exact List.perm_append_comm (l₁:=[_,_]) (l₂:=[_])
    | exact (.swap _ _ _ : List.Perm [_ ,_,_] _).trans
        (List.perm_append_comm (l₁:=[_,_]) (l₂:=[_]))

theorem Correct.rot_cube (u : G.Correct) (i : I) : G.rot (G.rot (G.rot i)) = i := by
  obtain ⟨_,_,_,_,_,r,h⟩ := u.stars i
  exact (r.pattern h).1

theorem Correct.rot_inj (u : G.Correct) : Function.Injective G.rot := by
  intro a b h
  rw [← u.rot_cube a,← u.rot_cube b,h]

theorem Correct.opp_inj (u : G.Correct) : Function.Injective G.opp := by
  intro a b h
  rw [← u.twice a,← u.twice b,h]

theorem Correct.succ_inj (u : G.Correct) : Function.Injective G.succ :=
  fun _ _ h => u.opp_inj (u.rot_inj h)

theorem Correct.vertex_at (u : G.Correct) (i : I) :
    ∃ v : Star (I × Bool), (∀ vs fs, Fits (G.diagram vs fs) v) ∧
      (∀ b, (i,b) ∈ [v.a,v.b,v.c,side v.a,side v.b,side v.c]) ∧
      (v.corners side).Perm (G.ring i) := by
  obtain ⟨h,a,b,c,p,local_ok,hx⟩ := u.stars i
  refine ⟨_,fun _ _ => local_ok.fits,?_,(local_ok.pattern hx).2⟩
  intro k
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl <;> cases p <;> cases k <;> simp [vertex,side]

theorem Correct.leg_at (u : G.Correct) {vs fs} (i : I) :
    (G.leg i).source (G.diagram vs fs) = (i,true) ∧
    (G.leg i).dest = (G.succ i,true) ∧ (G.leg i).angle.turn = G.turn (G.opp i) := by
  simp only [Leg.source,Leg.dest,leg,angle,diagram,rev]
  cases G.sign (G.opp i) <;> simp [Angle.orient,Angle.swap,plain,u.twice,succ]

theorem Correct.follow (u : G.Correct) {vs fs} (i : I) (f : Frame) :
    (G.leg i).follow (G.diagram vs fs) f = G.read i f := by
  rw [Leg.follow,(u.leg_at i).1,(u.leg_at (vs:=vs) (fs:=fs) i).2.2]
  rfl

end Cubic
end Negami

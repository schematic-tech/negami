import Negami.Diagram
import Negami.Walk

namespace Negami
set_option autoImplicit false

structure Symbol where
  raw : Link
  side : Nat
  rev : Nat
deriving Repr, Inhabited

structure Palette where
  views : Array Symbol
deriving Inhabited

@[inline] def Palette.info (p : Palette) (i : Nat) := p.views.getD i default
def Palette.size (p : Palette) := p.views.size
@[inline] def Palette.raw (p : Palette) (i : Nat) := (p.info i).raw
@[inline] def Palette.side (p : Palette) (i : Nat) := (p.info i).side
@[inline] def Palette.rev (p : Palette) (i : Nat) := (p.info i).rev

structure Stage where
  pal : Palette
  stars : Array (Star Nat)
deriving Inhabited

variable {X : Type}

-- An assignment of numerical symbols to the actual views. Every star
-- of the diagram occurs among the enumerated triples.
structure Represents (D : Diagram X) (u : Stage) (f : X → Nat) : Prop where
  valid : ∀ i, f i < u.pal.size
  raw : ∀ i, u.pal.raw (f i) = D.raw i
  side : ∀ i, u.pal.side (f i) = f (D.side i)
  rev : ∀ i, u.pal.rev (f i) = f (D.rev i)
  covers : ∀ v ∈ D.vertices, v.map f ∈ u.stars

def rawSymbol (e : Link) : Symbol :=
  ⟨e, rawLinks.idxOf e.other, rawLinks.idxOf e.reverse⟩

def rawPalette : Palette := ⟨(rawLinks.map rawSymbol).toArray⟩

def starts (name : Port) : Array Nat :=
  (Array.range rawPalette.size).filter fun i => (rawPalette.raw i).src == name

def initial : Stage := ⟨rawPalette, shapes.flatMap fun h =>
  (starts h.a).flatMap fun i => (starts h.b).flatMap fun j =>
  (starts h.c).map fun k => ⟨h,i,j,k⟩⟩

theorem raw_entry {e : Link} (ok : e ∈ rawLinks) :
    rawPalette.info (rawLinks.idxOf e) = rawSymbol e := by
  have lt := List.idxOf_lt_length_iff.mpr ok
  have found : rawPalette.views[rawLinks.idxOf e]? = some (rawSymbol e) := by
    simp only [rawPalette, List.getElem?_toArray, List.getElem?_map]
    rw [List.getElem?_eq_getElem lt, List.getElem_idxOf lt]
    rfl
  change Array.getD _ _ _ = _
  obtain ⟨bound, heq⟩ := getElem?_eq_some_iff.mp found
  unfold Array.getD
  split
  · exact heq
  · contradiction

theorem starts_mem {e : Link} (ok : e ∈ rawLinks) {name : Port} (hp : e.src = name) :
    rawLinks.idxOf e ∈ starts name := by
  apply Array.mem_filter.mpr
  constructor
  · apply Array.mem_range.mpr
    simpa [Palette.size, rawPalette] using List.idxOf_lt_length_iff.mpr ok
  · simp [Palette.raw,raw_entry ok,rawSymbol,hp]

theorem initial_ok (D : Diagram X) (h : Legal D) :
    Represents D initial (fun i => rawLinks.idxOf (D.raw i)) := by
  constructor
  · intro i
    simpa [initial, Palette.size, rawPalette] using List.idxOf_lt_length_iff.mpr (h.valid i)
  · intro i
    simp only [initial, Palette.raw,raw_entry (h.valid i),rawSymbol]
  · intro i
    simp only [initial, Palette.side,raw_entry (h.valid i),rawSymbol,h.opposite]
  · intro i
    simp only [initial, Palette.rev,raw_entry (h.valid i),rawSymbol,h.reverse]
  · intro v hv
    have a := h.stars v hv
    simp only [initial, Array.mem_flatMap, Array.mem_map]
    exact ⟨v.shape,a.allowed,_,starts_mem (h.valid v.a) a.typeA,
      _,starts_mem (h.valid v.b) a.typeB,_,starts_mem (h.valid v.c) a.typeC,rfl⟩

end Negami

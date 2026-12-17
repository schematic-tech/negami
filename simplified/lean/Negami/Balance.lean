import Negami.Frame

namespace Negami
set_option autoImplicit false

def Bag.total (u : Bag) : Nat := u.a + u.b + u.c + u.d + u.e + u.f

def Bag.part (u : Bag) (j : Nat) : Nat := u.count (2*j) + u.count (2*j+1)

theorem Bag.total_add (u v : Bag) : (u +. v).total = u.total + v.total := by
  simp only [Bag.total, Bag.add]
  omega

theorem Bag.count_add (u v : Bag) (i : Nat) :
    (u +. v).count i = u.count i + v.count i := by
  unfold count
  split <;> rfl

theorem Bag.part_add (u v : Bag) (i : Nat) :
    (u +. v).part i = u.part i + v.part i := by
  simp only [Bag.part,Bag.count_add]
  omega

def Balanced (u : Bag) : Prop :=
  (∀ i < 6, ∀ j < 6, u.count i = u.count j) ∧ (u.total = 0 → u.corners = 4)

theorem Balanced.parts {u : Bag} (bal : Balanced u) {i j : Nat} (oi : i<3) (oj : j<3) :
    u.part i = u.part j := by
  unfold Bag.part
  rw [bal.1 (2*i) (by omega) (2*j) (by omega), bal.1 (2*i+1) (by omega) (2*j+1) (by omega)]

-- Growth compares counts in a shortened reading to the actual reading.
-- The last inequality says that in the absence of a separating triple
-- the omitted occurrences of i do not outnumber the omitted j's.
structure Growth (u v : Bag) : Prop where
  nonempty : u.total = 0 → v.total = 0
  empty : v.total = 0 → u.total = 0 ∧ u.corners = v.corners
  parts : ∀ i < 3, ∀ j < 3, u.part i + v.part j = u.part j + v.part i
  order : ∀ i < 6, ∀ j < 6, ¬separates u.repeatable i j = true →
    v.count i + u.count j ≤ v.count j + u.count i

theorem split_mask {x y i j : Nat} :
    separates (x ||| y) i j = true ↔
        separates x i j = true ∨ separates y i j = true := by
  simp only [separates,List.any_eq_true,Bool.and_eq_true,Nat.testBit_or,Bool.or_eq_true]
  constructor
  · rintro ⟨t,mem,⟨h|h,a⟩,b⟩
    · exact Or.inl ⟨t,mem,⟨h,a⟩,b⟩
    · exact Or.inr ⟨t,mem,⟨h,a⟩,b⟩
  · rintro (⟨t,mem,⟨h,a⟩,b⟩|⟨t,mem,⟨h,a⟩,b⟩)
    · exact ⟨t,mem,⟨.inl h,a⟩,b⟩
    · exact ⟨t,mem,⟨.inr h,a⟩,b⟩

theorem Growth.refl (b : Bag) : Growth b b := by
  constructor
  · exact id
  · exact fun h => ⟨h,rfl⟩
  · intros; omega
  · intros; omega

theorem Growth.combine {a b c d : Bag} (h : Growth a c) (k : Growth b d) :
    Growth (a +. b) (c +. d) := by
  constructor
  · rw [Bag.total_add,Bag.total_add]
    intro eq
    rw [h.nonempty (by omega),k.nonempty (by omega)]
  · rw [Bag.total_add,Bag.total_add]
    intro eq
    obtain ⟨ha,hc⟩ := h.empty (by omega)
    obtain ⟨hb,hd⟩ := k.empty (by omega)
    simp [Bag.add, ha,hb,hc,hd]
  · intro i oi j oj
    simp only [Bag.part_add]
    have := h.parts i oi j oj
    have := k.parts i oi j oj
    omega
  · intro i oi j oj cut
    simp only [Bag.count_add]
    have p := h.order i oi j oj (fun u => cut (split_mask.mpr (.inl u)))
    have q := k.order i oi j oj (fun u => cut (split_mask.mpr (.inr u)))
    omega

theorem Growth.passes {u v : Bag} (h : Growth u v) (bal : Balanced v) :
    u.qualifies = true := by
  have eq₁ := h.parts 0 (by decide) 1 (by decide)
  have eq₂ := h.parts 0 (by decide) 2 (by decide)
  rw [bal.parts (i:=0) (j:=1) (by decide) (by decide)] at eq₁
  rw [bal.parts (i:=0) (j:=2) (by decide) (by decide)] at eq₂
  have h₁ : u.a + u.b = u.c + u.d := Nat.add_right_cancel eq₁
  have h₂ : u.a + u.b = u.e + u.f := Nat.add_right_cancel eq₂
  have same : (u.a + u.b != u.c + u.d || u.a + u.b != u.e + u.f) = false := by
    simp [← h₁, ← h₂]
  simp only [Bag.qualifies,same,Bool.false_eq_true,↓reduceIte]
  split
  · rename_i hh
    have hu : u.total = 0 := by
      rw [beq_iff_eq] at hh
      unfold Bag.total
      omega
    have hv := h.nonempty hu
    rw [(h.empty hv).2, bal.2 hv]
    rfl
  · simp only [List.all_eq_true,List.mem_range,Bool.or_eq_true,decide_eq_true_eq]
    intro i oi j oj
    by_cases p : separates u.repeatable i j = true
    · exact .inr p
    · have a := h.order i oi j oj p
      have b := bal.1 i oi j oj
      exact .inl (by omega)

end Negami

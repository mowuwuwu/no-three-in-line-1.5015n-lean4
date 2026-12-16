import CertificateLeafCover
import Mathlib.Tactic.FieldSimp

namespace CertificateLeafTree

open CertificateLeafCover

/-- The four child indices follow northeast-ascending Morton order. -/
def child (leaf : Leaf) (i j : Nat) : Leaf :=
  ⟨leaf.depth + 1, 2*leaf.x + i, 2*leaf.y + j⟩

private theorem bounds_low {d a : Nat} {t : ℝ}
    (hl : (a : ℝ)/2^d ≤ t) (ht : t ≤ (2*(a : ℝ)+1)/2^(d+1)) :
    ((2*a : Nat) : ℝ)/2^(d+1) ≤ t ∧ t ≤ (((2*a : Nat) : ℝ)+1)/2^(d+1) := by
  push_cast
  constructor
  · rw [pow_succ]
    convert hl using 1
    field_simp
  · exact ht

private theorem bounds_high {d a : Nat} {t : ℝ}
    (ht : (2*(a : ℝ)+1)/2^(d+1) ≤ t) (hu : t ≤ ((a : ℝ)+1)/2^d) :
    ((2*a+1 : Nat) : ℝ)/2^(d+1) ≤ t ∧ t ≤ (((2*a+1 : Nat) : ℝ)+1)/2^(d+1) := by
  push_cast
  constructor
  · exact ht
  · rw [pow_succ]
    convert hu using 1
    field_simp
    ring

theorem child_covers {leaf : Leaf} {x y : ℝ} (h : leaf.Covers x y) :
    (child leaf 0 0).Covers x y ∨ (child leaf 0 1).Covers x y ∨
    (child leaf 1 0).Covers x y ∨ (child leaf 1 1).Covers x y := by
  rcases h with ⟨hxL, hxU, hyL, hyU⟩
  rcases le_total x ((2*(leaf.x : ℝ)+1)/2^(leaf.depth+1)) with hx | hx <;>
    rcases le_total y ((2*(leaf.y : ℝ)+1)/2^(leaf.depth+1)) with hy | hy
  · obtain ⟨hxa, hxb⟩ := bounds_low hxL hx
    obtain ⟨hya, hyb⟩ := bounds_low hyL hy
    exact Or.inl ⟨hxa, hxb, hya, hyb⟩
  · obtain ⟨hxa, hxb⟩ := bounds_low hxL hx
    obtain ⟨hya, hyb⟩ := bounds_high hy hyU
    exact Or.inr (Or.inl ⟨hxa, hxb, hya, hyb⟩)
  · obtain ⟨hxa, hxb⟩ := bounds_high hx hxU
    obtain ⟨hya, hyb⟩ := bounds_low hyL hy
    exact Or.inr (Or.inr (Or.inl ⟨hxa, hxb, hya, hyb⟩))
  · obtain ⟨hxa, hxb⟩ := bounds_high hx hxU
    obtain ⟨hya, hyb⟩ := bounds_high hy hyU
    exact Or.inr (Or.inr (Or.inr ⟨hxa, hxb, hya, hyb⟩))

theorem upper_child_covers {leaf : Leaf} (he : leaf.x = leaf.y) {x y : ℝ}
    (hxy : x ≤ y) (h : leaf.Covers x y) :
    (child leaf 0 0).Covers x y ∨ (child leaf 0 1).Covers x y ∨ (child leaf 1 1).Covers x y := by
  rcases h with ⟨hxL, hxU, hyL, hyU⟩
  let m := (2*(leaf.x : ℝ)+1)/2^(leaf.depth+1)
  have hm : (2*(leaf.y : ℝ)+1)/2^(leaf.depth+1) = m := by simp [m, he]
  rcases le_total x m with hx | hx
  · obtain ⟨hxa, hxb⟩ := bounds_low hxL hx
    rcases le_total y m with hy | hy
    · obtain ⟨hya, hyb⟩ := bounds_low hyL (hm.symm ▸ hy)
      exact Or.inl ⟨hxa, hxb, hya, hyb⟩
    · obtain ⟨hya, hyb⟩ := bounds_high (hm.symm ▸ hy) hyU
      exact Or.inr (Or.inl ⟨hxa, hxb, hya, hyb⟩)
  · obtain ⟨hxa, hxb⟩ := bounds_high hx hxU
    obtain ⟨hya, hyb⟩ := bounds_high (hm.symm ▸ hx.trans hxy) hyU
    exact Or.inr (Or.inr ⟨hxa, hxb, hya, hyb⟩)

/-- Uniform nodes abbreviate complete subdivisions to a common depth. -/
inductive Quad where
  | uniform : Nat → Quad
  | split : Quad → Quad → Quad → Quad → Quad

/-- A diagonal box uses three children to enumerate the original upper rows. -/
inductive Upper where
  | uniform : Nat → Upper
  | split : Upper → Quad → Upper → Upper

def quadGrid : Nat → Leaf → List Leaf
  | 0, leaf => [leaf]
  | n+1, leaf => quadGrid n (child leaf 0 0) ++ quadGrid n (child leaf 0 1) ++
      quadGrid n (child leaf 1 0) ++ quadGrid n (child leaf 1 1)

def upperGrid : Nat → Leaf → List Leaf
  | 0, leaf => [leaf]
  | n+1, leaf => upperGrid n (child leaf 0 0) ++ quadGrid n (child leaf 0 1) ++
      upperGrid n (child leaf 1 1)

def Quad.leaves : Quad → Leaf → List Leaf
  | .uniform n, leaf => quadGrid n leaf
  | .split a b c d, leaf => a.leaves (child leaf 0 0) ++ b.leaves (child leaf 0 1) ++
      c.leaves (child leaf 1 0) ++ d.leaves (child leaf 1 1)

def Upper.leaves : Upper → Leaf → List Leaf
  | .uniform n, leaf => upperGrid n leaf
  | .split a b c, leaf => a.leaves (child leaf 0 0) ++ b.leaves (child leaf 0 1) ++
      c.leaves (child leaf 1 1)

private theorem covers_append {a b : List Leaf} {x y : ℝ}
    (h : (∃ leaf ∈ a, Leaf.Covers leaf x y) ∨ (∃ leaf ∈ b, Leaf.Covers leaf x y)) :
    ∃ leaf ∈ a ++ b, Leaf.Covers leaf x y := by
  obtain ⟨leaf, hm, hc⟩ | ⟨leaf, hm, hc⟩ := h
  · exact ⟨leaf, List.mem_append_left _ hm, hc⟩
  · exact ⟨leaf, List.mem_append_right _ hm, hc⟩

private theorem covers_split {a b c d : List Leaf} {x y : ℝ}
    (h : (∃ leaf ∈ a, Leaf.Covers leaf x y) ∨ (∃ leaf ∈ b, Leaf.Covers leaf x y) ∨
      (∃ leaf ∈ c, Leaf.Covers leaf x y) ∨ (∃ leaf ∈ d, Leaf.Covers leaf x y)) :
    ∃ leaf ∈ a ++ b ++ c ++ d, Leaf.Covers leaf x y := by
  rcases h with ha | hb | hc | hd
  · exact covers_append (Or.inl (covers_append (Or.inl (covers_append (Or.inl ha)))))
  · exact covers_append (Or.inl (covers_append (Or.inl (covers_append (Or.inr hb)))))
  · exact covers_append (Or.inl (covers_append (Or.inr hc)))
  · exact covers_append (Or.inr hd)

private theorem covers_upper_split {a b c : List Leaf} {x y : ℝ}
    (h : (∃ leaf ∈ a, Leaf.Covers leaf x y) ∨ (∃ leaf ∈ b, Leaf.Covers leaf x y) ∨
      (∃ leaf ∈ c, Leaf.Covers leaf x y)) : ∃ leaf ∈ a ++ b ++ c, Leaf.Covers leaf x y := by
  rcases h with ha | hb | hc
  · exact covers_append (Or.inl (covers_append (Or.inl ha)))
  · exact covers_append (Or.inl (covers_append (Or.inr hb)))
  · exact covers_append (Or.inr hc)

theorem quad_grid_covers (n : Nat) {leaf : Leaf} {x y : ℝ} (h : leaf.Covers x y) :
    ∃ l ∈ quadGrid n leaf, l.Covers x y := by
  induction n generalizing leaf with
  | zero => exact ⟨leaf, by simp [quadGrid], h⟩
  | succ n ih =>
    simp only [quadGrid]
    apply covers_split
    rcases child_covers h with ha | hb | hc | hd
    · exact Or.inl (ih ha)
    · exact Or.inr (Or.inl (ih hb))
    · exact Or.inr (Or.inr (Or.inl (ih hc)))
    · exact Or.inr (Or.inr (Or.inr (ih hd)))

theorem upper_grid_covers (n : Nat) {leaf : Leaf} (he : leaf.x = leaf.y)
    {x y : ℝ} (hxy : x ≤ y) (h : leaf.Covers x y) :
    ∃ l ∈ upperGrid n leaf, l.Covers x y := by
  induction n generalizing leaf with
  | zero => exact ⟨leaf, by simp [upperGrid], h⟩
  | succ n ih =>
    simp only [upperGrid]
    apply covers_upper_split
    rcases upper_child_covers he hxy h with ha | hb | hc
    · exact Or.inl (ih (by simp [child, he]) ha)
    · exact Or.inr (Or.inl (quad_grid_covers n hb))
    · exact Or.inr (Or.inr (ih (by simp [child, he]) hc))

theorem Quad.covers (tree : Quad) {leaf : Leaf} {x y : ℝ} (h : leaf.Covers x y) :
    ∃ l ∈ tree.leaves leaf, l.Covers x y := by
  induction tree generalizing leaf with
  | uniform n => exact quad_grid_covers n h
  | split a b c d ha hb hc hd =>
    simp only [Quad.leaves]
    apply covers_split
    rcases child_covers h with h₁ | h₂ | h₃ | h₄
    · exact Or.inl (ha h₁)
    · exact Or.inr (Or.inl (hb h₂))
    · exact Or.inr (Or.inr (Or.inl (hc h₃)))
    · exact Or.inr (Or.inr (Or.inr (hd h₄)))

theorem Upper.covers (tree : Upper) {leaf : Leaf} (he : leaf.x = leaf.y)
    {x y : ℝ} (hxy : x ≤ y) (h : leaf.Covers x y) :
    ∃ l ∈ tree.leaves leaf, l.Covers x y := by
  induction tree generalizing leaf with
  | uniform n => exact upper_grid_covers n he hxy h
  | split a b c ha hc =>
    simp only [Upper.leaves]
    apply covers_upper_split
    rcases upper_child_covers he hxy h with h₁ | h₂ | h₃
    · exact Or.inl (ha (by simp [child, he]) h₁)
    · exact Or.inr (Or.inl (b.covers h₂))
    · exact Or.inr (Or.inr (hc (by simp [child, he]) h₃))

def upperGridCount : Nat → Nat
  | 0 => 1
  | n+1 => upperGridCount n + 4^n + upperGridCount n

def Quad.count : Quad → Nat
  | .uniform n => 4^n
  | .split a b c d => a.count + b.count + c.count + d.count

def Upper.count : Upper → Nat
  | .uniform n => upperGridCount n
  | .split a b c => a.count + b.count + c.count

theorem quad_grid_length (n : Nat) (leaf : Leaf) : (quadGrid n leaf).length = 4^n := by
  induction n generalizing leaf with
  | zero => simp [quadGrid]
  | succ n ih => simp only [quadGrid, List.length_append, ih, pow_succ]; omega

theorem upper_grid_length (n : Nat) (leaf : Leaf) : (upperGrid n leaf).length = upperGridCount n := by
  induction n generalizing leaf with
  | zero => rfl
  | succ n ih => simp only [upperGrid, List.length_append, ih, quad_grid_length, upperGridCount]

theorem Quad.length_leaves (tree : Quad) (leaf : Leaf) : (tree.leaves leaf).length = tree.count := by
  induction tree generalizing leaf with
  | uniform n => exact quad_grid_length n leaf
  | split a b c d ha hb hc hd => simp [Quad.leaves, Quad.count, ha, hb, hc, hd, Nat.add_assoc]

theorem Upper.length_leaves (tree : Upper) (leaf : Leaf) : (tree.leaves leaf).length = tree.count := by
  induction tree generalizing leaf with
  | uniform n => exact upper_grid_length n leaf
  | split a b c ha hc => simp [Upper.leaves, Upper.count, Quad.length_leaves, ha, hc, Nat.add_assoc]

end CertificateLeafTree

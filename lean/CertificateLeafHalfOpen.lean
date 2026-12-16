import CertificateLeafTree
import Mathlib.Tactic.Tauto

namespace CertificateLeafHalfOpen

open CertificateLeafCover CertificateLeafTree

def halfOpen (leaf : Leaf) (x y : ℝ) : Prop :=
  (leaf.x : ℝ) / 2^leaf.depth ≤ x ∧ x < ((leaf.x : ℝ)+1) / 2^leaf.depth ∧
  (leaf.y : ℝ) / 2^leaf.depth ≤ y ∧ y < ((leaf.y : ℝ)+1) / 2^leaf.depth

open Classical in
noncomputable def hitCount (leaves : List Leaf) (x y : ℝ) : Nat :=
  leaves.countP fun leaf => decide (halfOpen leaf x y)

private theorem count_append (a b : List Leaf) (x y : ℝ) :
    hitCount (a ++ b) x y = hitCount a x y + hitCount b x y :=
  List.countP_append

private theorem count_singleton (leaf : Leaf) (x y : ℝ) [Decidable (halfOpen leaf x y)] :
    hitCount [leaf] x y = if halfOpen leaf x y then 1 else 0 := by
  by_cases h : halfOpen leaf x y <;> simp [hitCount, h]

private noncomputable abbrev midpoint (d a : Nat) : ℝ := (2*(a : ℝ)+1) / 2^(d+1)

private theorem mid_bounds (d a : Nat) :
    (a : ℝ)/2^d ≤ midpoint d a ∧ midpoint d a ≤ ((a : ℝ)+1)/2^d := by
  unfold midpoint
  rw [pow_succ]
  have hp : 0 < (2 : ℝ)^d := by positivity
  constructor <;> apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr <;> nlinarith

private theorem child_left_endpoint (d a : Nat) :
    (2*(a : ℝ))/2^(d+1) = (a : ℝ)/2^d := by
  rw [pow_succ]
  field_simp

private theorem child_right_endpoint (d a : Nat) :
    (2*(a : ℝ)+1+1)/2^(d+1) = ((a : ℝ)+1)/2^d := by
  rw [pow_succ]
  field_simp
  ring

private theorem halfopen_left {d a : Nat} {t : ℝ} :
    (2*(a : ℝ))/2^(d+1) ≤ t ∧ t < midpoint d a ↔
      ((a : ℝ)/2^d ≤ t ∧ t < ((a : ℝ)+1)/2^d) ∧ t < midpoint d a := by
  rw [child_left_endpoint]
  constructor
  · exact fun ⟨hl, hm⟩ => ⟨⟨hl, hm.trans_le (mid_bounds d a).2⟩, hm⟩
  · tauto

private theorem halfopen_right {d a : Nat} {t : ℝ} :
    midpoint d a ≤ t ∧ t < (2*(a : ℝ)+1+1)/2^(d+1) ↔
      ((a : ℝ)/2^d ≤ t ∧ t < ((a : ℝ)+1)/2^d) ∧ ¬ t < midpoint d a := by
  rw [child_right_endpoint, not_lt]
  constructor
  · exact fun ⟨hm, hu⟩ => ⟨⟨(mid_bounds d a).1.trans hm, hu⟩, hm⟩
  · tauto

private theorem halfopen_child00 {leaf : Leaf} {x y : ℝ} :
    halfOpen (child leaf 0 0) x y ↔
      halfOpen leaf x y ∧ x < midpoint leaf.depth leaf.x ∧ y < midpoint leaf.depth leaf.y := by
  simp only [halfOpen, child, Nat.add_zero, Nat.cast_mul, Nat.cast_ofNat]
  rw [← and_assoc, halfopen_left, and_assoc, halfopen_left]
  tauto

private theorem halfopen_child01 {leaf : Leaf} {x y : ℝ} :
    halfOpen (child leaf 0 1) x y ↔
      halfOpen leaf x y ∧ x < midpoint leaf.depth leaf.x ∧ ¬ y < midpoint leaf.depth leaf.y := by
  simp only [halfOpen, child, Nat.add_zero, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  rw [← and_assoc, halfopen_left, and_assoc, halfopen_right]
  tauto

private theorem halfopen_child10 {leaf : Leaf} {x y : ℝ} :
    halfOpen (child leaf 1 0) x y ↔
      halfOpen leaf x y ∧ ¬ x < midpoint leaf.depth leaf.x ∧ y < midpoint leaf.depth leaf.y := by
  simp only [halfOpen, child, Nat.add_zero, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  rw [← and_assoc, halfopen_right, and_assoc, halfopen_left]
  tauto

private theorem halfopen_child11 {leaf : Leaf} {x y : ℝ} :
    halfOpen (child leaf 1 1) x y ↔
      halfOpen leaf x y ∧ ¬ x < midpoint leaf.depth leaf.x ∧ ¬ y < midpoint leaf.depth leaf.y := by
  simp only [halfOpen, child, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  rw [← and_assoc, halfopen_right, and_assoc, halfopen_right]
  tauto

open Classical in
private theorem count_four {leaf : Leaf} {x y : ℝ} :
    ((if halfOpen (child leaf 0 0) x y then 1 else 0) +
      (if halfOpen (child leaf 0 1) x y then 1 else 0) +
      (if halfOpen (child leaf 1 0) x y then 1 else 0) +
      (if halfOpen (child leaf 1 1) x y then 1 else 0) : Nat) =
      if halfOpen leaf x y then 1 else 0 := by
  simp only [halfopen_child00, halfopen_child01, halfopen_child10, halfopen_child11]
  by_cases h : halfOpen leaf x y <;> by_cases hx : x < midpoint leaf.depth leaf.x <;>
    by_cases hy : y < midpoint leaf.depth leaf.y <;> simp [h, hx, hy]

open Classical in
private theorem count_three {leaf : Leaf} (he : leaf.x = leaf.y) {x y : ℝ} (hxy : x ≤ y) :
    ((if halfOpen (child leaf 0 0) x y then 1 else 0) +
      (if halfOpen (child leaf 0 1) x y then 1 else 0) +
      (if halfOpen (child leaf 1 1) x y then 1 else 0) : Nat) =
      if halfOpen leaf x y then 1 else 0 := by
  have hskip : ¬ halfOpen (child leaf 1 0) x y := by
    rw [halfopen_child10, he]
    exact fun h => h.2.1 (hxy.trans_lt h.2.2)
  simpa [hskip] using (count_four (leaf := leaf) (x := x) (y := y))

open Classical in
theorem quad_grid_count_hits (n : Nat) (leaf : Leaf) (x y : ℝ) :
    hitCount (quadGrid n leaf) x y = if halfOpen leaf x y then 1 else 0 := by
  induction n generalizing leaf with
  | zero => exact count_singleton leaf x y
  | succ n ih => simpa only [quadGrid, count_append, ih] using count_four (leaf := leaf)

open Classical in
theorem upper_grid_count_hits (n : Nat) (leaf : Leaf) (he : leaf.x = leaf.y) {x y : ℝ} (hxy : x ≤ y) :
    hitCount (upperGrid n leaf) x y = if halfOpen leaf x y then 1 else 0 := by
  induction n generalizing leaf with
  | zero => exact count_singleton leaf x y
  | succ n ih =>
    have h₀ : (child leaf 0 0).x = (child leaf 0 0).y := by simp [child, he]
    have h₁ : (child leaf 1 1).x = (child leaf 1 1).y := by simp [child, he]
    rw [upperGrid, count_append, count_append, ih _ h₀, quad_grid_count_hits, ih _ h₁]
    exact count_three he hxy

open Classical in
theorem quad_count_hits (tree : Quad) (leaf : Leaf) (x y : ℝ) :
    hitCount (tree.leaves leaf) x y = if halfOpen leaf x y then 1 else 0 := by
  induction tree generalizing leaf with
  | uniform n => exact quad_grid_count_hits n leaf x y
  | split a b c d ha hb hc hd =>
    simpa only [Quad.leaves, count_append, ha, hb, hc, hd] using count_four (leaf := leaf)

open Classical in
theorem upper_count_hits (tree : Upper) (leaf : Leaf) (he : leaf.x = leaf.y) {x y : ℝ} (hxy : x ≤ y) :
    hitCount (tree.leaves leaf) x y = if halfOpen leaf x y then 1 else 0 := by
  induction tree generalizing leaf with
  | uniform n => exact upper_grid_count_hits n leaf he hxy
  | split a b c ha hc =>
    have h₀ : (child leaf 0 0).x = (child leaf 0 0).y := by simp [child, he]
    have h₁ : (child leaf 1 1).x = (child leaf 1 1).y := by simp [child, he]
    rw [Upper.leaves, count_append, count_append, ha _ h₀, quad_count_hits, hc _ h₁]
    exact count_three he hxy

private theorem child_order {leaf : Leaf} (h : leaf.x < leaf.y) {i j : Nat} (hi : i ≤ 1) :
    (child leaf i j).x < (child leaf i j).y := by
  simp only [child]
  omega

private theorem quad_grid_order (n : Nat) {root : Leaf} (h : root.x < root.y) :
    ∀ leaf ∈ quadGrid n root, leaf.x < leaf.y := by
  induction n generalizing root with
  | zero => simpa [quadGrid] using h
  | succ n ih =>
    intro leaf hleaf
    simp only [quadGrid, List.mem_append] at hleaf
    rcases hleaf with (((ha | hb) | hc) | hd)
    · exact ih (child_order h (by decide)) leaf ha
    · exact ih (child_order h (by decide)) leaf hb
    · exact ih (child_order h (by decide)) leaf hc
    · exact ih (child_order h (by decide)) leaf hd

private theorem quad_order (tree : Quad) {root : Leaf} (h : root.x < root.y) :
    ∀ leaf ∈ tree.leaves root, leaf.x < leaf.y := by
  induction tree generalizing root with
  | uniform n => exact quad_grid_order n h
  | split a b c d ha hb hc hd =>
    intro leaf hleaf
    simp only [Quad.leaves, List.mem_append] at hleaf
    rcases hleaf with (((h₁ | h₂) | h₃) | h₄)
    · exact ha (child_order h (by decide)) leaf h₁
    · exact hb (child_order h (by decide)) leaf h₂
    · exact hc (child_order h (by decide)) leaf h₃
    · exact hd (child_order h (by decide)) leaf h₄

private theorem upper_grid_order (n : Nat) {root : Leaf} (h : root.x = root.y) :
    ∀ leaf ∈ upperGrid n root, leaf.x ≤ leaf.y := by
  induction n generalizing root with
  | zero => simpa [upperGrid] using h.le
  | succ n ih =>
    intro leaf hleaf
    simp only [upperGrid, List.mem_append] at hleaf
    rcases hleaf with ((ha | hb) | hc)
    · exact ih (by simp [child, h]) leaf ha
    · exact (quad_grid_order n (by simp [child, h]) leaf hb).le
    · exact ih (by simp [child, h]) leaf hc

private theorem upper_order (tree : Upper) {root : Leaf} (h : root.x = root.y) :
    ∀ leaf ∈ tree.leaves root, leaf.x ≤ leaf.y := by
  induction tree generalizing root with
  | uniform n => exact upper_grid_order n h
  | split a b c ha hc =>
    intro leaf hleaf
    simp only [Upper.leaves, List.mem_append] at hleaf
    rcases hleaf with ((h₁ | h₂) | h₃)
    · exact ha (by simp [child, h]) leaf h₁
    · exact (quad_order b (by simp [child, h]) leaf h₂).le
    · exact hc (by simp [child, h]) leaf h₃

private theorem reflected_half_open (leaf : Leaf) (x y : ℝ) :
    halfOpen leaf.reflect x y ↔ halfOpen leaf y x := by
  simp only [halfOpen, Leaf.reflect]
  tauto

private theorem diagonal_half_open (leaf : Leaf) (h : leaf.x = leaf.y) (x y : ℝ) :
    halfOpen leaf x y ↔ halfOpen leaf y x := by
  simp only [halfOpen, h]
  tauto

private theorem properly_below_diagonal {leaf : Leaf} (h : leaf.y < leaf.x) {x y : ℝ}
    (hc : halfOpen leaf x y) : y < x := by
  have hcast : (leaf.y : ℝ)+1 ≤ (leaf.x : ℝ) := by exact_mod_cast (show leaf.y+1 ≤ leaf.x by omega)
  have hmid : ((leaf.y : ℝ)+1) / 2^leaf.depth ≤ (leaf.x : ℝ) / 2^leaf.depth :=
    div_le_div_of_nonneg_right hcast (by positivity)
  exact hc.2.2.2.trans_le (hmid.trans hc.1)

open Classical in
private theorem count_cons (leaf : Leaf) (rest : List Leaf) (x y : ℝ) :
    hitCount (leaf :: rest) x y = hitCount rest x y + (if halfOpen leaf x y then 1 else 0) := by
  rw [hitCount, List.countP_cons, hitCount]
  simp only [decide_eq_true_eq]

private theorem indicator_eq {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) :
    (if p then 1 else 0 : Nat) = (if q then 1 else 0) := by
  by_cases hp : p
  · simp [hp, h.mp hp]
  · have hq : ¬ q := fun hq => hp (h.mpr hq)
    simp [hp, hq]

private theorem count_reflected_swap (leaves : List Leaf) (x y : ℝ) :
    hitCount (reflectedLeaves leaves) x y = hitCount (reflectedLeaves leaves) y x := by
  classical
  induction leaves with
  | nil => rfl
  | cons leaf rest ih =>
    simp only [reflectedLeaves, count_append] at ih ⊢
    by_cases h : leaf.x = leaf.y
    · have hb : (leaf.x != leaf.y) = false := by simp [h]
      simp only [List.filter_cons, hb, Bool.false_eq_true, ite_false, count_cons]
      rw [indicator_eq (diagonal_half_open leaf h x y)]
      omega
    · have hb : (leaf.x != leaf.y) = true := by simpa using h
      simp only [List.filter_cons, hb, ite_true, List.map_cons, count_cons]
      rw [indicator_eq (reflected_half_open leaf x y), indicator_eq (reflected_half_open leaf y x)]
      omega

open Classical in
theorem reflected_tree_count_hits (tree : Upper) (leaf : Leaf) (he : leaf.x = leaf.y) (x y : ℝ) :
    hitCount (reflectedLeaves (tree.leaves leaf)) x y = if halfOpen leaf x y then 1 else 0 := by
  suffices upperCase : ∀ u v : ℝ, u ≤ v →
      hitCount (reflectedLeaves (tree.leaves leaf)) u v = if halfOpen leaf u v then 1 else 0 by
    rcases le_total x y with hxy | hyx
    · exact upperCase x y hxy
    · rw [count_reflected_swap, upperCase y x hyx, diagonal_half_open leaf he y x]
  intro u v huv
  rw [reflectedLeaves, count_append, upper_count_hits tree leaf he huv]
  have hnone : hitCount ((tree.leaves leaf).filter (fun l => l.x != l.y) |>.map Leaf.reflect) u v = 0 := by
    rw [hitCount, List.countP_eq_zero]
    intro l hl hd
    obtain ⟨source, hs, rfl⟩ := List.mem_map.mp hl
    obtain ⟨hs, heq⟩ := List.mem_filter.mp hs
    have hn : source.x ≠ source.y := by simpa using heq
    have hstrict := lt_of_le_of_ne (upper_order tree he source hs) hn
    exact (properly_below_diagonal hstrict (by simpa using hd)).not_ge huv
  rw [hnone, Nat.add_zero]

theorem unique_hit_of_count_one {leaves : List Leaf} {x y : ℝ} (h : hitCount leaves x y = 1) :
    ∃! leaf, leaf ∈ leaves ∧ halfOpen leaf x y := by
  classical
  rw [hitCount, List.countP_eq_length_filter, List.length_eq_one_iff] at h
  obtain ⟨leaf, hs⟩ := h
  have he (l : Leaf) : l ∈ leaves ∧ halfOpen l x y ↔ l = leaf := by
    rw [← List.mem_singleton, ← hs, List.mem_filter, decide_eq_true_eq]
  exact ⟨leaf, (he leaf).mpr rfl, fun l h => (he l).mp h⟩

theorem pairwise_of_count_at_most_one (leaves : List Leaf)
    (h : ∀ x y : ℝ, hitCount leaves x y ≤ 1) :
    leaves.Pairwise fun a b => ∀ x y : ℝ, halfOpen a x y → ¬ halfOpen b x y := by
  classical
  induction leaves with
  | nil => exact .nil
  | cons leaf tail ih =>
    refine .cons ?_ (ih ?_)
    · intro other hmem x y hl hr
      have ht : 1 ≤ hitCount tail x y := by
        rw [hitCount, List.one_le_countP_iff]
        exact ⟨other, hmem, by simpa using hr⟩
      have hf := h x y
      rw [count_cons, ite_eq_left hl] at hf
      omega
    · intro x y
      have hf := h x y
      rw [count_cons] at hf
      omega

theorem nodup_of_pairwise (leaves : List Leaf)
    (h : leaves.Pairwise fun a b => ∀ x y : ℝ, halfOpen a x y → ¬ halfOpen b x y) :
    leaves.Nodup := by
  rw [List.nodup_iff_pairwise_ne]
  apply List.Pairwise.imp _ h
  intro a b hab he
  subst b
  have hpos : 0 < (2 : ℝ)^a.depth := by positivity
  have hlt (i : Nat) : (i : ℝ)/2^a.depth < ((i : ℝ)+1)/2^a.depth :=
    div_lt_div_of_pos_right (by linarith) hpos
  exact hab _ _ ⟨le_rfl, hlt a.x, le_rfl, hlt a.y⟩ ⟨le_rfl, hlt a.x, le_rfl, hlt a.y⟩

end CertificateLeafHalfOpen

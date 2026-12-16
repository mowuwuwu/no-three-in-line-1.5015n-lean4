import CertificateLeafFullCoverage
import CertificateLeafHalfOpen

namespace CertificateLeafPartition

open CertificateLeafCover CertificateLeafFullCoverage CertificateLeafHalfOpen

def fullLeaves : List Leaf := reflectedLeaves sourceLeaves

open Classical in
theorem full_leaves_hit_count (x y : ℝ) :
    hitCount fullLeaves x y = if 0 ≤ x ∧ x < 1 ∧ 0 ≤ y ∧ y < 1 then 1 else 0 := by
  simpa [fullLeaves, sourceLeaves, halfOpen] using
    reflected_tree_count_hits sourceTree ⟨0, 0, 0⟩ rfl x y

theorem full_leaves_partition {x y : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x < 1) (hy0 : 0 ≤ y) (hy1 : y < 1) :
    ∃! leaf, leaf ∈ fullLeaves ∧ halfOpen leaf x y := by
  classical
  apply unique_hit_of_count_one
  rw [full_leaves_hit_count, ite_eq_left ⟨hx0, hx1, hy0, hy1⟩]

theorem full_leaves_pairwise :
    fullLeaves.Pairwise fun a b => ∀ x y : ℝ, halfOpen a x y → ¬ halfOpen b x y := by
  classical
  apply pairwise_of_count_at_most_one
  intro x y
  rw [full_leaves_hit_count]
  split <;> decide

theorem full_leaves_nodup : fullLeaves.Nodup :=
  nodup_of_pairwise fullLeaves full_leaves_pairwise

theorem full_leaf_valid (leaf : Leaf) (hm : leaf ∈ fullLeaves) : leaf.Valid leaf.depth := by
  classical
  let x : ℝ := (leaf.x : ℝ)/2^leaf.depth
  let y : ℝ := (leaf.y : ℝ)/2^leaf.depth
  have hp : 0 < (2 : ℝ)^leaf.depth := by positivity
  have hlt (i : Nat) : (i : ℝ)/2^leaf.depth < ((i : ℝ)+1)/2^leaf.depth :=
    div_lt_div_of_pos_right (by linarith) hp
  have hc : halfOpen leaf x y := ⟨le_rfl, hlt leaf.x, le_rfl, hlt leaf.y⟩
  have hone : 1 ≤ hitCount fullLeaves x y := by
    rw [hitCount, List.one_le_countP_iff]
    exact ⟨leaf, hm, by simpa using hc⟩
  rw [full_leaves_hit_count] at hone
  split at hone
  next h =>
    have hx : (leaf.x : ℝ)/2^leaf.depth < 1 := h.2.1
    have hy : (leaf.y : ℝ)/2^leaf.depth < 1 := h.2.2.2
    have hX : (leaf.x : ℝ) < (2 : ℝ)^leaf.depth := by
      simpa only [one_mul] using (div_lt_iff₀ hp).mp hx
    have hY : (leaf.y : ℝ) < (2 : ℝ)^leaf.depth := by
      simpa only [one_mul] using (div_lt_iff₀ hp).mp hy
    exact ⟨le_rfl, by exact_mod_cast hX, by exact_mod_cast hY⟩
  next => omega

end CertificateLeafPartition

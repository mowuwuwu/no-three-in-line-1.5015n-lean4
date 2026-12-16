import CertificateWavefront
import CertificateLeafCover
import CertificateChordTube
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp

open Set CertificateWavefront

namespace CertificateGridMask

/-- A dyadic or uniform square grid cell represented in the verifier's rational box format. -/
def gridBox (M : Nat) (col row : Int) : RationalBox :=
  ⟨((col : ℚ) + 1/2)/M, ((row : ℚ) + 1/2)/M, (1:ℚ)/(2*M), (1:ℚ)/(2*M)⟩

private theorem axis_box_of_bounds {a M x : ℝ} (hM : 0 < M)
    (ha0 : 0 ≤ a) (haM : a+1 ≤ M) (haL : a ≤ x*M) (haU : x*M ≤ a+1) :
    (a+1/2)/M ∈ Icc (0:ℝ) 1 ∧ |x-(a+1/2)/M| ≤ 1/(2*M) := by
  constructor
  · constructor
    · exact div_nonneg (by linarith only [ha0]) hM.le
    · apply (div_le_iff₀ hM).mpr
      linarith only [haM]
  · have hhalf : 1/(2*M) = (1/2)/M := by ring
    rw [hhalf]
    apply abs_le.mpr
    constructor
    · rw [← neg_div]
      apply le_of_mul_le_mul_right _ hM
      rw [div_mul_cancel₀ _ hM.ne', sub_mul, div_mul_cancel₀ _ hM.ne']
      linarith only [haL]
    · apply le_of_mul_le_mul_right _ hM
      rw [div_mul_cancel₀ _ hM.ne', sub_mul, div_mul_cancel₀ _ hM.ne']
      linarith only [haU]

private theorem valid_grid_axis {M : Nat} (hM : 0 < M) {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    let a : ℤ := ⌊x*(M : ℝ)⌋
    (((a : ℝ)+1/2)/M) ∈ Icc (0:ℝ) 1 ∧
      |x-((a : ℝ)+1/2)/M| ≤ 1/(2*(M:ℝ)) := by
  intro a
  have hMR : 0 < (M:ℝ) := by exact_mod_cast hM
  have ha0 : 0 ≤ a := Int.floor_nonneg.mpr (mul_nonneg h0 hMR.le)
  have haL : (a:ℝ) ≤ x*M := Int.floor_le _
  have haU : x*(M:ℝ) < (a:ℝ)+1 := Int.lt_floor_add_one _
  have haM : a < (M:ℤ) := by
    apply Int.floor_lt.mpr
    push_cast
    exact (mul_lt_mul_of_pos_right h1 hMR).trans_eq (one_mul _)
  have haM1 : a+1 ≤ (M:ℤ) := by omega
  have ha0R : (0:ℝ) ≤ a := by exact_mod_cast ha0
  have haM1R : (a:ℝ)+1 ≤ (M:ℝ) := by exact_mod_cast haM1
  exact axis_box_of_bounds hMR ha0R haM1R haL haU.le

theorem gridBox_covers {M : Nat} (hM : 0 < M) {x y : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x < 1) (hy0 : 0 ≤ y) (hy1 : y < 1) :
    (gridBox M ⌊x*(M:ℝ)⌋ ⌊y*(M:ℝ)⌋).Covers x y := by
  have hx := valid_grid_axis hM hx0 hx1
  have hy := valid_grid_axis hM hy0 hy1
  unfold RationalBox.Covers gridBox
  push_cast
  exact ⟨hx.1, hy.1, ⟨hx0, hx1.le⟩, ⟨hy0, hy1.le⟩, hx.2, hy.2⟩

/-- The actual active point survives its grid cell's arrival-time mask. -/
theorem active_grid_mask {M : Nat} (hM : 0 < M) {x y X Y : ℝ} {leaf : RationalBox}
    (hx0 : 0 ≤ x) (hx1 : x < 1) (hy0 : 0 ≤ y) (hy1 : y < 1)
    (hLeaf : leaf.Covers X Y) (hActive : arrival x y ≤ arrival X Y) :
    (gridBox M ⌊x*(M:ℝ)⌋ ⌊y*(M:ℝ)⌋).lower ≤ leaf.upper :=
  active_implies_mask (gridBox_covers hM hx0 hx1 hy0 hy1) hLeaf hActive

/-- Dividing a refined integer row or column by SUB recovers the coarse index. -/
theorem refined_index_parent (M S : Nat) (hS : S ≠ 0) (x : ℝ) :
    ⌊x*((M*S : Nat) : ℝ)⌋ / (S : ℤ) = ⌊x*(M:ℝ)⌋ := by
  rw [Nat.cast_mul, ← mul_assoc]
  exact Int.mul_natCast_floor_div_cancel hS (x*(M:ℝ))

/-- A closed dyadic certificate leaf is covered by its exact rational verifier box. -/
theorem dyadic_leaf_box_covers {leaf : CertificateLeafCover.Leaf} {x y : ℝ}
    (hv : leaf.Valid leaf.depth) (hc : leaf.Covers x y) :
    (gridBox (2^leaf.depth) (leaf.x : ℤ) (leaf.y : ℤ)).Covers x y := by
  have hp : 0 < (2 : ℝ)^leaf.depth := by positivity
  have hNX : leaf.x+1 ≤ (2:Nat)^leaf.depth := hv.2.1
  have hNY : leaf.y+1 ≤ (2:Nat)^leaf.depth := hv.2.2
  have hx : (leaf.x : ℝ)+1 ≤ (2:ℝ)^leaf.depth := by exact_mod_cast hNX
  have hy : (leaf.y : ℝ)+1 ≤ (2:ℝ)^leaf.depth := by exact_mod_cast hNY
  have hxL := (div_le_iff₀ hp).mp hc.1
  have hxU := (le_div_iff₀ hp).mp hc.2.1
  have hyL := (div_le_iff₀ hp).mp hc.2.2.1
  have hyU := (le_div_iff₀ hp).mp hc.2.2.2
  have hX := axis_box_of_bounds hp (Nat.cast_nonneg leaf.x) hx hxL hxU
  have hY := axis_box_of_bounds hp (Nat.cast_nonneg leaf.y) hy hyL hyU
  have hxpos : 0 ≤ x := (div_nonneg (Nat.cast_nonneg leaf.x) hp.le).trans hc.1
  have hypos : 0 ≤ y := (div_nonneg (Nat.cast_nonneg leaf.y) hp.le).trans hc.2.2.1
  have hx1 : x ≤ 1 := hc.2.1.trans ((div_le_iff₀ hp).mpr (by simpa using hx))
  have hy1 : y ≤ 1 := hc.2.2.2.trans ((div_le_iff₀ hp).mpr (by simpa using hy))
  unfold RationalBox.Covers gridBox
  push_cast
  exact ⟨hX.1, hY.1, ⟨hxpos, hx1⟩, ⟨hypos, hy1⟩, hX.2, hY.2⟩

theorem scaled_line (scale x y s u : ℝ) :
    CertificateChordTube.line (scale*x) (scale*y) s (scale*u) =
      scale * CertificateChordTube.line x y s u := by
  unfold CertificateChordTube.line
  ring

/-- A real active chord point is bounded by the integral verifier's actual masked row maximum. -/
theorem active_chord_le_candidate_max {M : Nat} {leaf : RationalBox}
    {x y X Y u s cx cy s0 L R h ds : ℝ} (rho : ℤ → ℕ)
    (hM : 0 < M) (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hv0 : 0 ≤ CertificateChordTube.line x y s u)
    (hv1 : CertificateChordTube.line x y s u < 1)
    (hLeaf : leaf.Covers X Y)
    (hActive : arrival u (CertificateChordTube.line x y s u) ≤ arrival X Y)
    (hx : |(M:ℝ)*x-cx| ≤ h) (hy : |(M:ℝ)*y-cy| ≤ h)
    (hs : |s-s0| ≤ ds) (hL : L ≤ (M:ℝ)*u) (hR : (M:ℝ)*u ≤ R) :
    let row := ⌊(M:ℝ)*CertificateChordTube.line x y s u⌋
    let col := ⌊u*(M:ℝ)⌋
    rho row ≤ ((CertificateChordTube.candidateRows M
        (CertificateChordTube.lower cx cy s0 L R h ds)
        (CertificateChordTube.upper cx cy s0 L R h ds)).filter
      fun j => decide ((gridBox M col j).lower ≤ leaf.upper) = true).sup rho := by
  intro row col
  have hMR : (0:ℝ) < M := by exact_mod_cast hM
  have h0 : 0 ≤ (M:ℝ)*CertificateChordTube.line x y s u := mul_nonneg hMR.le hv0
  have h1 : (M:ℝ)*CertificateChordTube.line x y s u < M := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left hv1 hMR
  have hr := CertificateChordTube.chord_row_mem_candidates hx hy hs hL hR
    (by rw [scaled_line]; exact h0) (by rw [scaled_line]; exact h1)
  rw [scaled_line] at hr
  have hm : (gridBox M col row).lower ≤ leaf.upper := by
    unfold row col
    rw [mul_comm (M:ℝ)]
    exact active_grid_mask hM hu0 hu1 hv0 hv1 hLeaf hActive
  exact CertificateChordTube.candidate_density_le hr (decide_eq_true hm)

end CertificateGridMask




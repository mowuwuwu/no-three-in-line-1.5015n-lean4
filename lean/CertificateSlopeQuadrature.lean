import CertificateChordTube
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp

open Finset Set MeasureTheory

namespace CertificateSlopeQuadrature

noncomputable def edge (K k : Nat) : ℝ := -1 + 2*k/(K:ℝ)
noncomputable def midpoint (K k : Nat) : ℝ := -1 + (2*k+1)/(K:ℝ)

private theorem edge_mono {K i j : Nat} (h : i ≤ j) :
    edge K i ≤ edge K j := by
  have h' : (i : ℝ) ≤ j := by exact_mod_cast h
  unfold edge
  gcongr

private theorem edge_start (K : Nat) : edge K 0 = -1 := by simp [edge]

private theorem edge_end {K : Nat} (hK : 0 < K) : edge K K = 1 := by
  have hn : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  unfold edge
  field_simp
  ring

private theorem bin_width {K k : Nat} (hK : 0 < K) :
    edge K (k+1) - edge K k = 2/(K:ℝ) := by
  have hn : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  unfold edge
  push_cast
  field_simp
  ring

/-- A direction in a verifier bin is within the half-width used for the chord tube. -/
theorem midpoint_radius {K k : Nat} {s : ℝ}
    (hl : edge K k ≤ s) (hu : s ≤ edge K (k+1)) :
    |s-midpoint K k| ≤ 1/(K:ℝ) := by
  unfold edge at hl hu
  unfold midpoint
  push_cast at hu
  have hsum : (2*(k : ℝ)+1)/(K:ℝ) = 2*(k : ℝ)/(K:ℝ) + 1/(K:ℝ) := by ring
  simp only [hsum]
  have hsum' : 2*((k : ℝ)+1)/(K:ℝ) = 2*(k : ℝ)/(K:ℝ)+2/(K:ℝ) := by ring
  rw [hsum'] at hu
  have hadd : (2 : ℝ)/(K:ℝ) = 1/(K:ℝ)+1/(K:ℝ) := by ring
  rw [hadd] at hu
  exact abs_le.mpr ⟨by linarith only [hl], by linarith only [hu]⟩

/-- The verifier's rational prefactor strictly dominates the mathematical Radon prefactor. -/
theorem coefficient_le : 3 / Real.pi^2 ≤ (303963551 : ℝ) / 10^9 := by
  have hl := Real.pi_gt_d20
  have hp : 0 < Real.pi^2 := sq_pos_of_pos Real.pi_pos
  apply (div_le_iff₀ hp).mpr
  have hd : (0:ℝ) ≤ 3.14159265358979323846 := by norm_num
  have hs := mul_le_mul hl.le hl.le hd Real.pi_pos.le
  nlinarith only [hs]

/-- Integrate one squared-chord chart by summing its certified bin caps. -/
theorem chart_bound {K : Nat} (hK : 0 < K) {g : ℝ → ℝ} {caps : Nat → ℝ}
    (hg : IntervalIntegrable (fun s => g s^2) volume (-1) 1)
    (hn : ∀ s, 0 ≤ g s)
    (hc : ∀ k < K, ∀ s ∈ Ioo (edge K k) (edge K (k+1)), g s ≤ caps k) :
    (∫ s in (-1:ℝ)..1, g s^2) ≤
      ∑ k ∈ Finset.range K, (2/(K:ℝ)) * (caps k)^2 := by
  have hInt (k) (hk : k < K) :
      IntervalIntegrable (fun s => g s^2) volume (edge K k) (edge K (k+1)) := by
    apply hg.mono_set
    rw [Set.uIcc_of_le (edge_mono k.le_succ), Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    apply Set.Icc_subset_Icc
    · rw [← edge_start K]
      exact edge_mono (Nat.zero_le k)
    · rw [← edge_end hK]
      exact edge_mono hk
  have he := intervalIntegral.sum_integral_adjacent_intervals
    (a := edge K) hInt
  rw [edge_start, edge_end hK] at he
  rw [← he]
  apply Finset.sum_le_sum
  intro k hk
  have hk' := Finset.mem_range.mp hk
  rw [← bin_width (k := k) hK]
  apply CertificateChordTube.integral_le_strip_max (edge_mono k.le_succ) (hInt k hk')
  intro s hs
  have hu := hc k hk' s hs
  simp only [pow_two]
  exact mul_le_mul hu hu (hn s) ((hn s).trans hu)

noncomputable def alpha (g h : ℝ → ℝ) : ℝ :=
  (3/Real.pi^2) * ((∫ s in (-1:ℝ)..1, g s^2) + (∫ s in (-1:ℝ)..1, h s^2))

noncomputable def score (K : Nat) (capG capH : Nat → ℝ) : ℝ :=
  ((303963551:ℝ) / 10^9) * (2/(K:ℝ)) *
    (∑ k ∈ Finset.range K, ((capG k)^2 + (capH k)^2))

/-- Pointwise chord caps for the two charts imply the verifier's weighted score bound. -/
theorem alpha_le_score {K : Nat} (hK : 0 < K) {g h : ℝ → ℝ} {capG capH : Nat → ℝ}
    (hg : IntervalIntegrable (fun s => g s^2) volume (-1) 1)
    (hh : IntervalIntegrable (fun s => h s^2) volume (-1) 1)
    (hng : ∀ s, 0 ≤ g s) (hnh : ∀ s, 0 ≤ h s)
    (hcg : ∀ k < K, ∀ s ∈ Ioo (edge K k) (edge K (k+1)), g s ≤ capG k)
    (hch : ∀ k < K, ∀ s ∈ Ioo (edge K k) (edge K (k+1)), h s ≤ capH k) :
    alpha g h ≤ score K capG capH := by
  have hbg := chart_bound hK hg hng hcg
  have hbh := chart_bound hK hh hnh hch
  have hn (f : ℝ → ℝ) : 0 ≤ ∫ s in (-1:ℝ)..1, f s^2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun s _ => sq_nonneg (f s)
  unfold alpha score
  calc
    _ ≤ ((303963551:ℝ) / 10^9) *
        ((∑ k ∈ Finset.range K, (2/(K:ℝ))*(capG k)^2) +
          (∑ k ∈ Finset.range K, (2/(K:ℝ))*(capH k)^2)) :=
      mul_le_mul coefficient_le (add_le_add hbg hbh)
        (add_nonneg (hn g) (hn h)) (by norm_num)
    _ = _ := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, ← Finset.sum_add_distrib]
      ring

end CertificateSlopeQuadrature



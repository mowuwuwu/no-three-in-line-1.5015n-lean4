import EulerTotientAsymptotic
import MoebiusInvSqSixOverPiSq

/-! Lemma 2.1 with the exact coefficient and a uniform error constant. -/

open ArithmeticFunction
open NoThreeInLine.TotientAsymptotic
open NoThreeInLine.MoebiusInvSq
open Filter
open scoped BigOperators Topology

namespace TotientRadonConstant

noncomputable def summand (d : ℕ) : ℝ := (moebius d : ℝ) / (d : ℝ) ^ 2

private theorem abs_shifted_le_telescoping {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    |summand (k + (m + 1))| ≤
      1 / ((m : ℝ) + k) - 1 / ((m : ℝ) + k + 1) := by
  have hmk : 0 < (m : ℝ) + k := by
    have hr : 1 ≤ (m : ℝ) := by exact_mod_cast hm
    positivity
  have hcast : ((k + (m + 1) : ℕ) : ℝ) = (m : ℝ) + k + 1 := by
    push_cast
    ring
  calc
    _ ≤ 1 / ((m : ℝ) + k + 1) ^ 2 := by
      rw [summand, abs_div, abs_of_nonneg (sq_nonneg (((k + (m + 1) : ℕ) : ℝ))), hcast]
      exact div_le_div_of_nonneg_right (abs_moebius_le_one_real _) (sq_nonneg _)
    _ ≤ _ := by
      have hh : 0 < (m : ℝ) + (k : ℝ) + 1 := by positivity
      field_simp
      nlinarith

private theorem partial_tail_bound {m : ℕ} (hm : 1 ≤ m) (N : ℕ) :
    |∑ k ∈ Finset.range N, summand (k + (m + 1))| ≤ 1 / (m : ℝ) := by
  have htel :
      (∑ k ∈ Finset.range N, (1 / ((m : ℝ) + k) - 1 / ((m : ℝ) + k + 1))) =
        1 / (m : ℝ) - 1 / ((m : ℝ) + N) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  calc
    _ ≤ ∑ k ∈ Finset.range N, |summand (k + (m + 1))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range N,
        (1 / ((m : ℝ) + k) - 1 / ((m : ℝ) + k + 1)) :=
      Finset.sum_le_sum fun k _ => abs_shifted_le_telescoping hm k
    _ ≤ _ := by rw [htel]; exact sub_le_self _ (by positivity)

theorem moebius_tail_le {m : ℕ} (hm : 1 ≤ m) :
    |moebiusInvSqSum m - 6 / Real.pi ^ 2| ≤ 1 / (m : ℝ) := by
  have hsum : HasSum summand (6 / Real.pi ^ 2) := hasSum_moebius_div_sq
  have hshift : Summable (fun k => summand (k + (m + 1))) :=
    (summable_nat_add_iff (m + 1)).mpr hsum.summable
  have htail : |∑' k : ℕ, summand (k + (m + 1))| ≤ 1 / (m : ℝ) :=
    le_of_tendsto hshift.hasSum.tendsto_sum_nat.abs
      (Eventually.of_forall (partial_tail_bound hm))
  have hprefix : (∑ d ∈ Finset.range (m + 1), summand d) = moebiusInvSqSum m := by
    have hset : (Finset.range (m + 1)).erase 0 = Finset.Icc 1 m := by
      ext d
      simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]
      omega
    rw [← Finset.sum_erase_add _ summand (Finset.mem_range.mpr (Nat.succ_pos m)), hset]
    simp [summand, moebiusInvSqSum]
  have htotal := hsum.summable.sum_add_tsum_nat_add (m + 1)
  rw [hsum.tsum_eq, hprefix] at htotal
  rw [← htotal, show moebiusInvSqSum m -
        (moebiusInvSqSum m + ∑' k : ℕ, summand (k + (m + 1))) =
          -(∑' k : ℕ, summand (k + (m + 1))) by ring, abs_neg]
  exact htail

theorem reciprocal_totient_error_le_nine {m : ℕ} (hm : 1 ≤ m) :
    |totientRecipSumR m - (6 / Real.pi ^ 2) * Real.log (m : ℝ)| ≤ 9 := by
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ : (0 : ℝ) < m := zero_lt_one.trans_le hm₁
  have hlog₀ := Real.log_nonneg hm₁
  have hlog : Real.log (m : ℝ) ≤ m := (Real.log_le_sub_one_of_pos hm₀).trans (by linarith)
  have hprod : |(moebiusInvSqSum m - 6 / Real.pi ^ 2) * Real.log (m : ℝ)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hlog₀]
    calc
      _ ≤ (1 / (m : ℝ)) * Real.log (m : ℝ) :=
        mul_le_mul_of_nonneg_right (moebius_tail_le hm) hlog₀
      _ ≤ (1 / (m : ℝ)) * (m : ℝ) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = 1 := div_mul_cancel₀ 1 hm₀.ne'
  have hbase := abs_totientRecipSumR_sub_moebius_log_le_eight hm
  rw [show totientRecipSumR m - (6 / Real.pi ^ 2) * Real.log (m : ℝ) =
    (totientRecipSumR m - moebiusInvSqSum m * Real.log (m : ℝ)) +
      (moebiusInvSqSum m - 6 / Real.pi ^ 2) * Real.log (m : ℝ) by ring]
  exact (abs_add_le ..).trans (by linarith)

end TotientRadonConstant

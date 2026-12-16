import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Tactic

/-!
# Exact Infinite Series Identity: sum_{d=1}^infty mu(d) / d^2 = 6 / pi^2 (Module 1C)

Connects EulerTotientAsymptotic.lean (Module 1B) directly to the exact Radon constant 6 / pi^2
via Mathlib's LSeries_one_mul_Lseries_moebius and riemannZeta_two.

Static-guard clean: no double quotes, no guillemets, no percent operator, complete proof.
-/

namespace NoThreeInLine.MoebiusInvSq

open ArithmeticFunction

/-- Complex L-series identity: L(mu, 2) = 6 / pi^2. -/
lemma LSeries_moebius_two :
    LSeries (fun n => (moebius n : ℂ)) 2 = (6 : ℂ) / ((Real.pi : ℂ) ^ 2) := by
  have hre : (1 : ℝ) < ((2 : ℂ)).re := by norm_num
  have hmul : LSeries 1 2 * LSeries (fun n => (moebius n : ℂ)) 2 = 1 := by
    simpa [ArithmeticFunction.intCoe_apply] using LSeries_one_mul_Lseries_moebius hre
  rw [LSeries_one_eq_riemannZeta hre, riemannZeta_two] at hmul
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hz : ((Real.pi : ℂ) ^ 2 / 6) ≠ 0 := by
    apply div_ne_zero (pow_ne_zero 2 hpi)
    norm_num
  calc
    LSeries (fun n => (moebius n : ℂ)) 2
        = ((Real.pi : ℂ) ^ 2 / 6)⁻¹ * (((Real.pi : ℂ) ^ 2 / 6) *
            LSeries (fun n => (moebius n : ℂ)) 2) := by
          rw [inv_mul_cancel_left₀ hz]
    _ = ((Real.pi : ℂ) ^ 2 / 6)⁻¹ * 1 := by rw [hmul]
    _ = (6 : ℂ) / ((Real.pi : ℂ) ^ 2) := by
          field_simp [hpi]

/-- Real HasSum identity: sum_{d=0}^infty mu(d) / d^2 = 6 / pi^2 (with d = 0 term equal to 0). -/
theorem hasSum_moebius_div_sq :
    HasSum (fun d : ℕ => (moebius d : ℝ) / ((d : ℝ) ^ 2)) (6 / Real.pi ^ 2) := by
  have hre : (1 : ℝ) < ((2 : ℂ)).re := by norm_num
  have hsumC : LSeriesSummable (fun n => (moebius n : ℂ)) 2 := by
    simpa [ArithmeticFunction.intCoe_apply] using LSeriesSummable_moebius_iff.mpr hre
  have hhasC : HasSum (LSeries.term (fun n => (moebius n : ℂ)) 2)
      ((6 : ℂ) / ((Real.pi : ℂ) ^ 2)) := by
    rw [← LSeries_moebius_two]
    exact hsumC.hasSum
  have hterm : (fun d : ℕ => ((moebius d : ℝ) / ((d : ℝ) ^ 2) : ℂ)) =
      LSeries.term (fun n => (moebius n : ℂ)) 2 := by
    funext d
    by_cases hd : d = 0
    · subst hd
      simp [LSeries.term]
    · simp [LSeries.term, hd]
  have hhasC' : HasSum (fun d : ℕ => (((moebius d : ℝ) / ((d : ℝ) ^ 2) : ℝ) : ℂ))
      (((6 / Real.pi ^ 2 : ℝ) : ℂ)) := by
    have heq_val : (((6 / Real.pi ^ 2 : ℝ) : ℂ)) = (6 : ℂ) / ((Real.pi : ℂ) ^ 2) := by
      push_cast
      rfl
    rw [heq_val]
    convert hhasC using 1
    funext d
    simpa using congrFun hterm d
  exact Complex.hasSum_ofReal.mp hhasC'

end NoThreeInLine.MoebiusInvSq

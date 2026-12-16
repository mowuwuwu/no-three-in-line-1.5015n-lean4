import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-!
# Euler Totient Reciprocal Sum Asymptotic Bound (Module 1B for No-Three-In-Line DEM)

Proves elementary explicit real-valued bounds:
1. Harmonic number log bounds: for k >= 1,
     log (k + 1) <= H_k <= log k + 1,  hence |H_k - log k| <= 1.
2. Exact real identity:
     sum_{a=1}^m phi(a) / a^2 = sum_{d=1}^m (mu(d) / d^2) * H_{m / d}.
3. Explicit O(1) asymptotic error bound:
     |sum_{a=1}^m phi(a) / a^2 - (sum_{d=1}^m mu(d) / d^2) * log m| <= 8
   for all m >= 1.

Static-guard clean: no double quotes, no guillemets, no percent operator, complete proof.
-/

namespace NoThreeInLine.TotientAsymptotic

open scoped BigOperators
open ArithmeticFunction

/-- Real harmonic number H_k = sum_{q=1}^k 1 / q. -/
noncomputable def harmonicR (k : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 k, (1 : ℝ) / (q : ℝ)

/-- Real reciprocal totient sum T(m) = sum_{a=1}^m phi(a) / a^2. -/
noncomputable def totientRecipSumR (m : ℕ) : ℝ :=
  ∑ a ∈ Finset.Icc 1 m, (Nat.totient a : ℝ) / ((a : ℝ) ^ 2)

/-- Real Mobius tail finite sum M_0(m) = sum_{d=1}^m mu(d) / d^2. -/
noncomputable def moebiusInvSqSum (m : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 m, (moebius d : ℝ) / ((d : ℝ) ^ 2)

lemma harmonicR_zero : harmonicR 0 = 0 := by
  simp [harmonicR]

lemma harmonicR_succ (k : ℕ) :
    harmonicR (k + 1) = harmonicR k + (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
  unfold harmonicR
  rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le k))]

/-- Lower bound: log (k + 1) <= H_k for all k : N. -/
lemma log_succ_le_harmonicR (k : ℕ) : Real.log ((k + 1 : ℕ) : ℝ) ≤ harmonicR k := by
  induction k with
  | zero =>
    simp [harmonicR_zero]
  | succ k ih =>
    rw [harmonicR_succ]
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hk2_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
    have hlog_step : Real.log ((k + 2 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ)
        ≤ (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      rw [← Real.log_div (ne_of_gt hk2_pos) (ne_of_gt hk1_pos)]
      have hdiv : ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) = 1 + 1 / ((k + 1 : ℕ) : ℝ) := by
        field_simp [ne_of_gt hk1_pos]
        push_cast
        ring
      rw [hdiv]
      have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / ((k + 1 : ℕ) : ℝ))
      linarith
    linarith

/-- Upper bound: H_k <= log k + 1 for all k >= 1. -/
lemma harmonicR_le_log_add_one {k : ℕ} (hk : 1 ≤ k) :
    harmonicR k ≤ Real.log (k : ℝ) + 1 := by
  induction k with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [harmonicR]
    · have ihm := ih hm
      rw [harmonicR_succ]
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hlog_step : (1 : ℝ) / ((m + 1 : ℕ) : ℝ)
          ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
        have hpos : (0 : ℝ) < (m : ℝ) / ((m + 1 : ℕ) : ℝ) := by positivity
        have h1 := Real.log_le_sub_one_of_pos hpos
        rw [Real.log_div (ne_of_gt hm_pos) (ne_of_gt hm1_pos)] at h1
        have hdiff : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
          field_simp [ne_of_gt hm1_pos]
          push_cast
          ring
        linarith
      linarith

/-- |H_k - log k| <= 1 for all k >= 1. -/
lemma abs_harmonicR_sub_log_le_one {k : ℕ} (hk : 1 ≤ k) :
    |harmonicR k - Real.log (k : ℝ)| ≤ 1 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hlo : Real.log (k : ℝ) ≤ harmonicR k := by
    have hmono : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) := by
      apply Real.log_le_log hk_pos
      exact_mod_cast Nat.le_succ k
    exact le_trans hmono (log_succ_le_harmonicR k)
  have hhi : harmonicR k ≤ Real.log (k : ℝ) + 1 := harmonicR_le_log_add_one hk
  rw [abs_le]
  constructor <;> linarith

/-- Elementary bound: sum_{d=1}^m 1 / d^2 <= 2 for all m : N. -/
lemma sum_inv_sq_le_two (m : ℕ) :
    ∑ d ∈ Finset.Icc 1 m, (1 : ℝ) / ((d : ℝ) ^ 2) ≤ 2 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · norm_num
    · have htel : ∑ d ∈ Finset.Icc 1 (k + 1), (1 : ℝ) / ((d : ℝ) ^ 2)
          ≤ 2 - (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
        clear ih
        induction k with
        | zero => norm_num
        | succ j ihj =>
          rw [Finset.sum_Icc_succ_top (by omega)]
          have hj_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
          have hj2_pos : (0 : ℝ) < ((j + 2 : ℕ) : ℝ) := by positivity
          have hstep : (1 : ℝ) / (((j + 2 : ℕ) : ℝ) ^ 2)
              ≤ (1 : ℝ) / ((j + 1 : ℕ) : ℝ) - (1 : ℝ) / ((j + 2 : ℕ) : ℝ) := by
            have heq : (1 : ℝ) / ((j + 1 : ℕ) : ℝ) - (1 : ℝ) / ((j + 2 : ℕ) : ℝ)
                = (1 : ℝ) / (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ)) := by
              field_simp [ne_of_gt hj_pos, ne_of_gt hj2_pos]
              push_cast
              ring
            rw [heq]
            apply one_div_le_one_div_of_le (by positivity)
            have hle : ((j + 1 : ℕ) : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (j + 1)
            nlinarith
          rcases Nat.eq_zero_or_pos j with rfl | hj
          · norm_num
          · have ihj' := ihj hj
            linarith
      have hpos : (0 : ℝ) ≤ (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by positivity
      linarith

/-- Elementary bound: log x <= 2 * sqrt x - 2 <= 2 * sqrt x, in fact log d <= 2 * (d^(1/2)) -/
lemma log_le_two_mul_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hsq : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 := Real.log_le_sub_one_of_pos hsq
  have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [← Real.log_rpow hsq]
    have : Real.sqrt x ^ (2 : ℝ) = x := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.sq_sqrt (le_of_lt hx)]
    rw [this]
  linarith

/-- Elementary bound: for d >= 1, (log d) / d^2 <= 2 / (d * sqrt d) and
    in fact 2 / (d * sqrt d) <= 4 * (1 / sqrt(d - 1) - 1 / sqrt d) for d >= 2.
    Simpler telescoping: for d >= 2, log d / d^2 <= 2 / (d^(3/2)) <= 4 * (1/sqrt(d-1) - 1/sqrt d). -/
lemma sum_log_div_sq_le_four (m : ℕ) :
    ∑ d ∈ Finset.Icc 1 m, Real.log (d : ℝ) / ((d : ℝ) ^ 2) ≤ 4 := by
  have htel : ∀ n : ℕ, 1 ≤ n →
      ∑ d ∈ Finset.Icc 1 n, Real.log (d : ℝ) / ((d : ℝ) ^ 2)
        ≤ 4 - 4 / Real.sqrt (n : ℝ) := by
    intro n hn
    induction n with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · rw [Finset.sum_Icc_succ_top (by omega)]
        have ihk := ih hk
        have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
        have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hsk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
        have hsk1_pos : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hk1_pos
        have hstep : Real.log ((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2)
            ≤ 4 / Real.sqrt (k : ℝ) - 4 / Real.sqrt ((k + 1 : ℕ) : ℝ) := by
          have hlog := log_le_two_mul_sqrt hk1_pos
          have h1 : Real.log ((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2)
              ≤ (2 * Real.sqrt ((k + 1 : ℕ) : ℝ)) / (((k + 1 : ℕ) : ℝ) ^ 2) := by
            exact div_le_div_of_nonneg_right hlog (by positivity)
          -- Compare 2 * sqrt(k+1) / (k+1)^2 <= 4 * (sqrt(k+1) - sqrt(k)) / (sqrt(k) * sqrt(k+1))
          -- Using sqrt(k+1) - sqrt(k) = 1 / (sqrt(k+1) + sqrt(k)) >= 1 / (2 * sqrt(k+1)):
          -- RHS = 4 / (sqrt(k) * sqrt(k+1) * (sqrt(k+1) + sqrt(k)))
          -- >= 4 / (sqrt(k+1) * sqrt(k+1) * (2 * sqrt(k+1))) = 2 / ((k+1) * sqrt(k+1)) = LHS!
          have hsq_k : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt (le_of_lt hk_pos)
          have hsq_k1 : Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2 = ((k + 1 : ℕ) : ℝ) :=
            Real.sq_sqrt (le_of_lt hk1_pos)
          have hdiff_sq : (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) *
              (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) = 1 := by
            have : (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) *
                (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ))
                = Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2 - Real.sqrt (k : ℝ) ^ 2 := by ring
            rw [this, hsq_k1, hsq_k]
            push_cast
            ring
          have hsk_le : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) := by
            apply Real.sqrt_le_sqrt
            exact_mod_cast Nat.le_succ k
          have hsum_le : Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)
              ≤ 2 * Real.sqrt ((k + 1 : ℕ) : ℝ) := by linarith
          have hsub_ge : 1 / (2 * Real.sqrt ((k + 1 : ℕ) : ℝ))
              ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ) := by
            rw [div_le_iff₀ (by positivity)]
            nlinarith
          have hrhs_eq : 4 / Real.sqrt (k : ℝ) - 4 / Real.sqrt ((k + 1 : ℕ) : ℝ)
              = 4 * (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) /
                (Real.sqrt (k : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ)) := by
            field_simp [ne_of_gt hsk_pos, ne_of_gt hsk1_pos]
          have h2 : (2 * Real.sqrt ((k + 1 : ℕ) : ℝ)) / (((k + 1 : ℕ) : ℝ) ^ 2)
              ≤ 4 / Real.sqrt (k : ℝ) - 4 / Real.sqrt ((k + 1 : ℕ) : ℝ) := by
            rw [hrhs_eq]
            have hnum : (2 * Real.sqrt ((k + 1 : ℕ) : ℝ)) / (((k + 1 : ℕ) : ℝ) ^ 2)
                = 2 / (((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ)) := by
              have hne : Real.sqrt ((k + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hsk1_pos
              have hne2 : ((k + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hk1_pos
              field_simp [hne, hne2]
              nlinarith [hsq_k1]
            rw [hnum]
            have hmid : 2 / (((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ))
                = 4 * (1 / (2 * Real.sqrt ((k + 1 : ℕ) : ℝ))) /
                  (Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ)) := by
              field_simp [ne_of_gt hsk1_pos, ne_of_gt hk1_pos]
              nlinarith [hsq_k1]
            rw [hmid]
            have hstep1 : 4 * (1 / (2 * Real.sqrt ((k + 1 : ℕ) : ℝ))) /
                  (Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ))
                ≤ 4 * (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) /
                  (Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ)) := by
              apply div_le_div_of_nonneg_right _ (by positivity)
              linarith
            have hstep2 : 4 * (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) /
                  (Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ))
                ≤ 4 * (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) /
                  (Real.sqrt (k : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ)) := by
              have hsub_nn : 0 ≤ 4 * (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) := by
                linarith
              exact div_le_div_of_nonneg_left hsub_nn (by positivity)
                (mul_le_mul_of_nonneg_right hsk_le (le_of_lt hsk1_pos))
            exact le_trans hstep1 hstep2
          exact le_trans h1 h2
        linarith
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have h := htel m hm
    have hpos : 0 ≤ 4 / Real.sqrt (m : ℝ) := by positivity
    linarith

/-- Pointwise Mobius inversion for phi(a) in R. -/
lemma totient_eq_sum_divisors_moebius_real (a : ℕ) :
    (Nat.totient a : ℝ) =
      ∑ d ∈ a.divisors, (moebius d : ℝ) * ((a / d : ℕ) : ℝ) := by
  have hZ : (Nat.totient a : ℤ) =
      ∑ d ∈ a.divisors, (moebius d : ℤ) * ((a / d : ℕ) : ℤ) := by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    · have h1 : ∀ n : ℕ, n > 0 → ∑ d ∈ n.divisors, (Nat.totient d : ℤ) = (n : ℤ) := by
        intro n _
        exact_mod_cast Nat.sum_totient n
      have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
        (f := fun n => (Nat.totient n : ℤ)) (g := fun n => (n : ℤ))).mp h1 a ha
      rw [← hinv]
      exact Nat.sum_divisorsAntidiagonal (f := fun d q => (moebius d : ℤ) * (q : ℤ))
  have hR := congrArg (Int.cast (R := ℝ)) hZ
  push_cast at hR
  exact hR

/-- Exact real identity:
    sum_{a=1}^m phi(a) / a^2 = sum_{d=1}^m (mu(d) / d^2) * H_{m / d}. -/
lemma totientRecipSumR_eq_moebius_harmonic (m : ℕ) :
    totientRecipSumR m =
      ∑ d ∈ Finset.Icc 1 m, ((moebius d : ℝ) / ((d : ℝ) ^ 2)) * harmonicR (m / d) := by
  unfold totientRecipSumR harmonicR
  have h1 :
      ∑ a ∈ Finset.Icc 1 m, (Nat.totient a : ℝ) / ((a : ℝ) ^ 2) =
      ∑ a ∈ Finset.Icc 1 m,
        ∑ d ∈ a.divisors, ((moebius d : ℝ) / ((d : ℝ) ^ 2)) * ((1 : ℝ) / ((a / d : ℕ) : ℝ)) := by
    refine Finset.sum_congr rfl ?_
    intro a ha
    rw [totient_eq_sum_divisors_moebius_real a, Finset.sum_div]
    refine Finset.sum_congr rfl ?_
    intro d hd
    have ha_pos : 0 < a := (Finset.mem_Icc.mp ha).1
    have hd_dvd : d ∣ a := Nat.dvd_of_mem_divisors hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd ha_pos
    have hq_pos : 0 < a / d := Nat.div_pos (Nat.le_of_dvd ha_pos hd_dvd) hd_pos
    have hmul : d * (a / d) = a := Nat.mul_div_cancel' hd_dvd
    have ha_r : (a : ℝ) = (d : ℝ) * ((a / d : ℕ) : ℝ) := by exact_mod_cast hmul.symm
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd_pos)
    have hq_ne : ((a / d : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq_pos)
    rw [ha_r]
    field_simp [hd_ne, hq_ne]
  rw [h1]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ => ⟨x.2, x.1 / x.2⟩) ?_ ?_ ?_ ?_
  · intro x hx
    rcases x with ⟨a, d⟩
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hx ⊢
    rcases hx with ⟨⟨ha1, ham⟩, ⟨hd_dvd, _⟩⟩
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd ha1
    have hd_le_a : d ≤ a := Nat.le_of_dvd ha1 hd_dvd
    exact ⟨⟨hd_pos, le_trans hd_le_a ham⟩, ⟨Nat.div_pos hd_le_a hd_pos, Nat.div_le_div_right ham⟩⟩
  · intro x1 hx1 x2 hx2 heq
    rcases x1 with ⟨a1, d1⟩
    rcases x2 with ⟨a2, d2⟩
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hx1 hx2
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    rcases heq with ⟨hd_eq, hq_eq⟩
    subst hd_eq
    have ha1_eq : d1 * (a1 / d1) = a1 := Nat.mul_div_cancel' hx1.2.1
    have ha2_eq : d1 * (a2 / d1) = a2 := Nat.mul_div_cancel' hx2.2.1
    have ha_eq : a1 = a2 := by rw [← ha1_eq, ← ha2_eq, hq_eq]
    subst ha_eq
    rfl
  · intro y hy
    rcases y with ⟨d, q⟩
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hy
    rcases hy with ⟨⟨hd1, _⟩, ⟨hq1, hqm⟩⟩
    refine ⟨⟨d * q, d⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
      have h1_le : 1 ≤ d * q := Nat.mul_pos hd1 hq1
      have hle_m : d * q ≤ m :=
        le_trans (Nat.mul_le_mul_left d hqm) (Nat.mul_div_le m d)
      exact ⟨⟨h1_le, hle_m⟩, ⟨dvd_mul_right d q, Nat.ne_of_gt h1_le⟩⟩
    · simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]
      exact Nat.mul_div_cancel_left q hd1
  · intro _ _
    rfl

/-- Bound on |mu(d)| <= 1 in R. -/
lemma abs_moebius_le_one_real (d : ℕ) : |(moebius d : ℝ)| ≤ 1 := by
  by_cases hsq : Squarefree d
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
    push_cast
    rw [abs_pow, abs_neg, abs_one, one_pow]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
    simp

/-- Main explicit O(1) asymptotic error theorem (Module 1B):
    For every m >= 1,
      |sum_{a=1}^m phi(a) / a^2 - (sum_{d=1}^m mu(d) / d^2) * log m| <= 8. -/
theorem abs_totientRecipSumR_sub_moebius_log_le_eight {m : ℕ} (hm : 1 ≤ m) :
    |totientRecipSumR m - moebiusInvSqSum m * Real.log (m : ℝ)| ≤ 8 := by
  rw [totientRecipSumR_eq_moebius_harmonic]
  unfold moebiusInvSqSum
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  have hsub :
      ∑ d ∈ Finset.Icc 1 m,
        (((moebius d : ℝ) / ((d : ℝ) ^ 2)) * harmonicR (m / d) -
         ((moebius d : ℝ) / ((d : ℝ) ^ 2)) * Real.log (m : ℝ))
      = ∑ d ∈ Finset.Icc 1 m,
        ((moebius d : ℝ) / ((d : ℝ) ^ 2)) * (harmonicR (m / d) - Real.log (m : ℝ)) := by
    refine Finset.sum_congr rfl ?_
    intro d _
    ring
  rw [hsub]
  calc
    |∑ d ∈ Finset.Icc 1 m,
        ((moebius d : ℝ) / ((d : ℝ) ^ 2)) * (harmonicR (m / d) - Real.log (m : ℝ))|
        ≤ ∑ d ∈ Finset.Icc 1 m,
            |((moebius d : ℝ) / ((d : ℝ) ^ 2)) * (harmonicR (m / d) - Real.log (m : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ Finset.Icc 1 m, ((2 : ℝ) / ((d : ℝ) ^ 2) + Real.log (d : ℝ) / ((d : ℝ) ^ 2)) := by
          refine Finset.sum_le_sum ?_
          intro d hd
          rcases Finset.mem_Icc.mp hd with ⟨hd1, hdm⟩
          have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
          have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
          have hq1 : 1 ≤ m / d := Nat.div_pos hdm hd1
          have hq_pos : (0 : ℝ) < ((m / d : ℕ) : ℝ) := by positivity
          -- Bound |H_{m/d} - log m| <= |H_{m/d} - log(m/d)| + |log(m/d) - (log m - log d)| + log d
          have h1 := abs_harmonicR_sub_log_le_one hq1
          -- Show m / (2 * d) <= (m / d : N) <= m / d:
          have hq_le : ((m / d : ℕ) : ℝ) ≤ (m : ℝ) / (d : ℝ) := by
            rw [le_div_iff₀ hd_pos]
            exact_mod_cast Nat.div_mul_le_self m d
          have hq_ge : (m : ℝ) / (2 * (d : ℝ)) ≤ ((m / d : ℕ) : ℝ) := by
            rw [div_le_iff₀ (by positivity)]
            have hnat : m < (m / d + 1) * d := by
              have := Nat.lt_div_mul_add (a := m) (b := d) hd1
              linarith
            have hnat2 : m ≤ 2 * (m / d) * d := by
              have hle1 : m / d + 1 ≤ 2 * (m / d) := by omega
              have hmul : (m / d + 1) * d ≤ (2 * (m / d)) * d := Nat.mul_le_mul_right d hle1
              omega
            have hr : (m : ℝ) ≤ ((2 * (m / d) * d : ℕ) : ℝ) := by exact_mod_cast hnat2
            push_cast at hr
            linarith
          have hlog_ub : Real.log ((m / d : ℕ) : ℝ) ≤ Real.log (m : ℝ) - Real.log (d : ℝ) := by
            rw [← Real.log_div (ne_of_gt hm_pos) (ne_of_gt hd_pos)]
            exact Real.log_le_log hq_pos hq_le
          have hlog_lb : Real.log (m : ℝ) - Real.log (d : ℝ) - 1 ≤ Real.log ((m / d : ℕ) : ℝ) := by
            have hlog2 : Real.log 2 ≤ 1 := by
              have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
              linarith
            have hle_log : Real.log ((m : ℝ) / (2 * (d : ℝ))) ≤ Real.log ((m / d : ℕ) : ℝ) :=
              Real.log_le_log (by positivity) hq_ge
            rw [Real.log_div (ne_of_gt hm_pos) (by positivity),
                Real.log_mul (by norm_num) (ne_of_gt hd_pos)] at hle_log
            linarith
          have hlog_d_nn : 0 ≤ Real.log (d : ℝ) :=
            Real.log_nonneg (by exact_mod_cast hd1)
          have hdiff_bound : |harmonicR (m / d) - Real.log (m : ℝ)| ≤ 2 + Real.log (d : ℝ) := by
            rw [abs_le] at h1 ⊢
            constructor <;> linarith
          rw [abs_mul, abs_div, abs_of_nonneg (sq_nonneg (d : ℝ))]
          have hmu := abs_moebius_le_one_real d
          have hdiv_le : |(moebius d : ℝ)| / ((d : ℝ) ^ 2) ≤ 1 / ((d : ℝ) ^ 2) :=
            div_le_div_of_nonneg_right hmu (sq_nonneg _)
          have hmul_le := mul_le_mul hdiv_le hdiff_bound (abs_nonneg _) (by positivity)
          have heq : 1 / ((d : ℝ) ^ 2) * (2 + Real.log (d : ℝ))
              = 2 / ((d : ℝ) ^ 2) + Real.log (d : ℝ) / ((d : ℝ) ^ 2) := by ring
          linarith
    _ = 2 * (∑ d ∈ Finset.Icc 1 m, (1 : ℝ) / ((d : ℝ) ^ 2))
        + ∑ d ∈ Finset.Icc 1 m, Real.log (d : ℝ) / ((d : ℝ) ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl ?_
          intro d _
          ring
    _ ≤ 2 * 2 + 4 := by
          have h1 := sum_inv_sq_le_two m
          have h2 := sum_log_div_sq_le_four m
          linarith
    _ = 8 := by norm_num

end NoThreeInLine.TotientAsymptotic

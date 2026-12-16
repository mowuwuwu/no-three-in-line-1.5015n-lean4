import GammaMinusOneTail
import NibbleGammaEventOne
import NibbleClockWeights
import TypicalLipschitzExtension
import Mathlib.Tactic.LinearCombination

/-! Full Lemma 4.3a (`\Gamma_r^{(-1)}`) for the finite round law:
1. Asymptotic Chernoff log-cube and quadratic moment tail budgets.
2. Lattice collinearity and primitive step-size invariance helpers.
3. Exact definitions and bounds for Events 2-6 of `\Gamma_r`.
4. Unified `GoodSystem` packaging (`TightenedGood` -> `FullGood` on single
   `0 -> 1` flips) and the overall failure probability bound under `roundLaw`. -/

open GridLineSupports RawNibbleProcess RawNibbleLaw NibbleClockWeights NibbleGammaEventOne
open PrefixBernoulli WeightedBernoulliChernoff GammaMinusOneTail Filter
open scoped BigOperators Classical

namespace NibbleGammaSystem

section AsymptoticBudgets

/-- For any positive `κ` and `A`, `exp (-κ * (log n)^3) ≤ n^(-A)` eventually. -/
theorem eventually_exp_neg_log_cube_le {κ A : ℝ} (hκ : 0 < κ) (hA : 0 ≤ A) :
    ∀ᶠ n : ℕ in atTop, Real.exp (-κ * (Real.log (n : ℝ)) ^ 3) ≤ (n : ℝ) ^ (-A) := by
  let L : ℝ := max 1 (Real.sqrt (A / κ))
  have hL1 : 1 ≤ L := le_max_left _ _
  have hLsq : A / κ ≤ L ^ 2 := by
    calc
      A / κ = (Real.sqrt (A / κ)) ^ 2 := (Real.sq_sqrt (div_nonneg hA hκ.le)).symm
      _ ≤ L ^ 2 := by
        have hs0 : 0 ≤ Real.sqrt (A / κ) := Real.sqrt_nonneg _
        exact pow_le_pow_left₀ hs0 (le_max_right _ _) 2
  let N : ℕ := Nat.ceil (Real.exp L) + 1
  refine eventually_atTop.mpr ⟨N, ?_⟩
  intro n hn
  have hn_exp : Real.exp L ≤ (n : ℝ) := by
    have h1 : Real.exp L ≤ (Nat.ceil (Real.exp L) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (Real.exp L) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.le_trans (Nat.le_succ _) hn)
    exact h1.trans h2
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (Real.exp_pos L) hn_exp
  have hlog_ge : L ≤ Real.log (n : ℝ) := (Real.le_log_iff_exp_le hn_pos).mpr hn_exp
  have hlog_pos : 0 ≤ Real.log (n : ℝ) := (zero_le_one.trans hL1).trans hlog_ge
  have hsq : A / κ ≤ (Real.log (n : ℝ)) ^ 2 :=
    hLsq.trans (pow_le_pow_left₀ (zero_le_one.trans hL1) hlog_ge 2)
  have hmul : A ≤ κ * (Real.log (n : ℝ)) ^ 2 := by nlinarith [(div_le_iff₀ hκ).mp hsq]
  have hcube : A * Real.log (n : ℝ) ≤ κ * (Real.log (n : ℝ)) ^ 3 := by
    calc
      A * Real.log (n : ℝ) ≤ (κ * (Real.log (n : ℝ)) ^ 2) * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_right hmul hlog_pos
      _ = κ * (Real.log (n : ℝ)) ^ 3 := by ring
  rw [Real.rpow_def_of_pos hn_pos (-A)]
  apply Real.exp_le_exp.mpr
  linarith

/-- If base `b ≤ (n : ℝ) ^ (-β)` with `0 < β` and exponent `k ≥ c * (log n)^2`
with `0 < c`, then `b ^ k ≤ exp (-β * c * (log n)^3)`. -/
theorem rpow_log_square_le_exp {n : ℕ} {b β c k : ℝ}
    (hn : 3 ≤ n) (hb0 : 0 ≤ b) (hb : b ≤ (n : ℝ) ^ (-β))
    (hβ : 0 < β) (hc : 0 ≤ c) (hk : c * (Real.log (n : ℝ)) ^ 2 ≤ k) :
    b ^ k ≤ Real.exp (-β * c * (Real.log (n : ℝ)) ^ 3) := by
  have hn_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn_exp : Real.exp 1 ≤ (n : ℝ) := by
    have hexp : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    exact hexp.le.trans hn_real
  have hlog1 : 1 ≤ Real.log (n : ℝ) := (Real.le_log_iff_exp_le hn_pos).mpr hn_exp
  have hk_pos : 0 ≤ k := (mul_nonneg hc (sq_nonneg _)).trans hk
  by_cases hbz : b = 0
  · subst b
    by_cases hkz : k = 0
    · have hc0 : c = 0 := by
        by_contra hne
        have hpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hne)
        have : 0 < k := lt_of_lt_of_le (mul_pos hpos (pow_pos (by linarith) 2)) hk
        linarith
      simp [hkz, hc0]
    · rw [Real.zero_rpow hkz]
      exact (Real.exp_pos _).le
  · have hb_pos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hbz)
    have hlogb : Real.log b ≤ -β * Real.log (n : ℝ) := by
      have h1 : Real.log b ≤ Real.log ((n : ℝ) ^ (-β)) := Real.log_le_log hb_pos hb
      rwa [Real.log_rpow hn_pos (-β)] at h1
    rw [Real.rpow_def_of_pos hb_pos k]
    apply Real.exp_le_exp.mpr
    calc
      Real.log b * k ≤ (-β * Real.log (n : ℝ)) * k := mul_le_mul_of_nonneg_right hlogb hk_pos
      _ = -(β * Real.log (n : ℝ) * k) := by ring
      _ ≤ -(β * Real.log (n : ℝ) * (c * (Real.log (n : ℝ)) ^ 2)) := by
        apply neg_le_neg
        exact mul_le_mul_of_nonneg_left hk (mul_nonneg hβ.le (by linarith))
      _ = -β * c * (Real.log (n : ℝ)) ^ 3 := by ring

/-- Combined eventual Chernoff log-cube bound for multiplicative tails. -/
theorem eventually_chernoff_log_cube_le {C β c A : ℝ}
    (hβ : 0 < β) (hc : 0 < c) (hA : 0 ≤ A) :
    ∀ᶠ n : ℕ in atTop,
      ∀ {b k : ℝ}, 0 ≤ b → b ≤ C * (n : ℝ) ^ (-β) → c * (Real.log (n : ℝ)) ^ 2 ≤ k →
        b ^ k ≤ (n : ℝ) ^ (-A) := by
  let N0 : ℕ := Nat.ceil ((max 1 C) ^ (2 / β)) + 3
  have hExp := eventually_exp_neg_log_cube_le (κ := (β / 2) * c) (by positivity) hA
  filter_upwards [hExp, eventually_ge_atTop N0] with n hEn hnN b k hb0 hbC hk
  have hn3 : 3 ≤ n := le_trans (Nat.le_add_left 3 _) hnN
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 3) hn3)
  have hC_le : max 1 C ≤ (n : ℝ) ^ (β / 2) := by
    have h1 : (max 1 C) ^ (2 / β) ≤ (n : ℝ) := by
      have hceil : (max 1 C) ^ (2 / β) ≤ (Nat.ceil ((max 1 C) ^ (2 / β)) : ℝ) := Nat.le_ceil _
      have hnat : (Nat.ceil ((max 1 C) ^ (2 / β)) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast le_trans (Nat.le_add_right _ 3) hnN
      exact hceil.trans hnat
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) h1 (show 0 ≤ β / 2 by positivity)
    rw [← Real.rpow_mul (by positivity), show (2 / β) * (β / 2) = 1 by field_simp [hβ.ne'],
      Real.rpow_one] at hpow
    exact hpow
  have hb_half : b ≤ (n : ℝ) ^ (-(β / 2)) := by
    calc
      b ≤ C * (n : ℝ) ^ (-β) := hbC
      _ ≤ max 1 C * (n : ℝ) ^ (-β) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hn_pos.le _)
      _ ≤ (n : ℝ) ^ (β / 2) * (n : ℝ) ^ (-β) :=
        mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ (β / 2 + -β) := (Real.rpow_add hn_pos _ _).symm
      _ = (n : ℝ) ^ (-(β / 2)) := by ring_nf
  have hrpow := rpow_log_square_le_exp hn3 hb0 hb_half (by positivity) hc.le hk
  have heq : -((β / 2) * c) * (Real.log (n : ℝ)) ^ 3 = -(β / 2) * c * (Real.log (n : ℝ)) ^ 3 := by ring
  rw [← heq] at hrpow
  exact hrpow.trans hEn

/-- Eventual polynomial tail bound for the `m`-th moment Markov estimate in Event 6. -/
theorem eventually_quad_moment_budget {C β A : ℝ} (m : ℕ)
    (hC : 0 ≤ C) (hm : A < (m : ℝ) * β) :
    ∀ᶠ n : ℕ in atTop, (C * (n : ℝ) ^ (-β)) ^ m ≤ (n : ℝ) ^ (-A) := by
  have hmpos : 0 < (m : ℝ) * β - A := sub_pos.mpr hm
  let N0 : ℕ := Nat.ceil ((max 1 C ^ m) ^ (1 / ((m : ℝ) * β - A))) + 1
  refine eventually_atTop.mpr ⟨N0, ?_⟩
  intro n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := le_trans (Nat.le_add_left 1 _) hn
    exact_mod_cast this
  have h1 : (max 1 C ^ m) ^ (1 / ((m : ℝ) * β - A)) ≤ (n : ℝ) := by
    have hc1 := Nat.le_ceil ((max 1 C ^ m) ^ (1 / ((m : ℝ) * β - A)))
    have hc2 : (Nat.ceil ((max 1 C ^ m) ^ (1 / ((m : ℝ) * β - A))) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast le_trans (Nat.le_add_right _ 1) hn
    exact hc1.trans hc2
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) h1 hmpos.le
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hmpos.ne', Real.rpow_one] at hpow
  calc
    (C * (n : ℝ) ^ (-β)) ^ m = C ^ m * ((n : ℝ) ^ (-β)) ^ m := mul_pow _ _ _
    _ ≤ (max 1 C) ^ m * ((n : ℝ) ^ (-β)) ^ m :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hC (le_max_right _ _) m)
        (pow_nonneg (Real.rpow_nonneg hn_pos.le _) m)
    _ = (max 1 C) ^ m * (n : ℝ) ^ (-((m : ℝ) * β)) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ (-β)) m, ← Real.rpow_mul hn_pos.le, neg_mul, mul_comm β]
    _ ≤ (n : ℝ) ^ ((m : ℝ) * β - A) * (n : ℝ) ^ (-((m : ℝ) * β)) :=
      mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hn_pos.le _)
    _ = (n : ℝ) ^ (((m : ℝ) * β - A) + -((m : ℝ) * β)) := (Real.rpow_add hn_pos _ _).symm
    _ = (n : ℝ) ^ (-A) := by ring_nf

end AsymptoticBudgets

section GeometryStepSize

/-- Collinearity transfer between two distinct points on a line. -/
theorem det_collinear_trans {o u a b x : Point} (hou : o ≠ u) (hab : a ≠ b)
    (ha : det o u a = 0) (hb : det o u b = 0) : det a b x = 0 ↔ det o u x = 0 := by
  have hparallel : (u.1 - o.1) * (b.2 - a.2) - (u.2 - o.2) * (b.1 - a.1) = 0 := by
    unfold det at ha hb
    linear_combination hb - ha
  have hshift : det o u x = (u.1 - o.1) * (x.2 - a.2) - (u.2 - o.2) * (x.1 - a.1) := by
    unfold det at ha ⊢
    linear_combination ha
  have h1 : (u.1 - o.1) * det a b x = (b.1 - a.1) * det o u x := by
    rw [hshift]
    unfold det
    linear_combination -(x.1 - a.1) * hparallel
  have h2 : (u.2 - o.2) * det a b x = (b.2 - a.2) * det o u x := by
    rw [hshift]
    unfold det
    linear_combination -(x.2 - a.2) * hparallel
  constructor
  · intro hz
    rw [hz, mul_zero] at h1 h2
    by_contra hne
    exact hab (Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp h1.symm).resolve_right hne)).symm
      (sub_eq_zero.mp ((mul_eq_zero.mp h2.symm).resolve_right hne)).symm)
  · intro hz
    rw [hz, mul_zero] at h1 h2
    by_contra hne
    exact hou (Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hne)).symm
      (sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hne)).symm)

theorem det_self_right (a b : Point) : det a b b = 0 := by
  unfold det
  ring

theorem det_self_left (a b : Point) : det a b a = 0 := by
  unfold det
  ring

theorem det_swap_two (a b c : Point) : det a b c = - det a c b := by
  unfold det
  ring

/-- Two lines `L(v, u)` and `L(z, z')` with `det v u z' ≠ 0` meet in at most one point. -/
theorem inter_line_unique {v u z z' w1 w2 : Point}
    (hvu : v ≠ u) (hzz : z ≠ z') (hnot : det v u z' ≠ 0)
    (hw1a : det v u w1 = 0) (hw1b : det z z' w1 = 0)
    (hw2a : det v u w2 = 0) (hw2b : det z z' w2 = 0) : w1 = w2 := by
  by_contra hne
  have hL1 : det v u z' = 0 ↔ det w1 w2 z' = 0 :=
    (det_collinear_trans hvu hne hw1a hw2a).symm
  have hL2 : det w1 w2 z' = 0 ↔ det z z' z' = 0 :=
    det_collinear_trans hzz hne hw1b hw2b
  have hz' : det v u z' = 0 := (hL1.trans hL2).mpr (det_self_right z z')
  exact hnot hz'

private theorem natAbs_mul_eq_of_det_zero {dx dy ex ey : ℤ} (h : dx * ey - dy * ex = 0) :
    dx.natAbs * ey.natAbs = dy.natAbs * ex.natAbs := by
  have heq : dx * ey = dy * ex := sub_eq_zero.mp h
  have hnat : (dx * ey).natAbs = (dy * ex).natAbs := congrArg Int.natAbs heq
  simpa only [Int.natAbs_mul] using hnat

private theorem primitive_max_eq_of_cross {a b c d : ℕ}
    (ha0 : 0 < a ∨ 0 < b) (hc0 : 0 < c ∨ 0 < d) (hcross : a * d = b * c) :
    max a b / Nat.gcd a b = max c d / Nat.gcd c d := by
  let g := Nat.gcd a b
  let h := Nat.gcd c d
  have hg : 0 < g := by
    rcases ha0 with ha | hb
    · exact Nat.gcd_pos_of_pos_left b ha
    · exact Nat.gcd_pos_of_pos_right a hb
  have hh : 0 < h := by
    rcases hc0 with hc | hd
    · exact Nat.gcd_pos_of_pos_left d hc
    · exact Nat.gcd_pos_of_pos_right c hd
  let u := a / g
  let v := b / g
  let p := c / h
  let q := d / h
  have ha_eq : a = u * g := (Nat.div_mul_cancel (Nat.gcd_dvd_left a b)).symm
  have hb_eq : b = v * g := (Nat.div_mul_cancel (Nat.gcd_dvd_right a b)).symm
  have hc_eq : c = p * h := (Nat.div_mul_cancel (Nat.gcd_dvd_left c d)).symm
  have hd_eq : d = q * h := (Nat.div_mul_cancel (Nat.gcd_dvd_right c d)).symm
  have huv : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd hg
  have hpq : Nat.Coprime p q := Nat.coprime_div_gcd_div_gcd hh
  have hmul_uv : u * q = v * p := by
    have h1 : (u * q) * (g * h) = (v * p) * (g * h) := by
      calc
        (u * q) * (g * h) = (u * g) * (q * h) := by ring
        _ = a * d := by rw [← ha_eq, ← hd_eq]
        _ = b * c := hcross
        _ = (v * g) * (p * h) := by rw [← hb_eq, ← hc_eq]
        _ = (v * p) * (g * h) := by ring
    exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hg hh) h1
  have hu_dvd_p : u ∣ p := huv.dvd_of_dvd_mul_left ⟨q, hmul_uv.symm⟩
  have hqu_pv : q * u = p * v := by
    calc q * u = u * q := Nat.mul_comm _ _
      _ = v * p := hmul_uv
      _ = p * v := Nat.mul_comm _ _
  have hp_dvd_u : p ∣ u := hpq.dvd_of_dvd_mul_left ⟨v, hqu_pv⟩
  have hv_dvd_q : v ∣ q := huv.symm.dvd_of_dvd_mul_left ⟨p, hmul_uv⟩
  have hq_dvd_v : q ∣ v := hpq.symm.dvd_of_dvd_mul_left ⟨u, hqu_pv.symm⟩
  have hup : u = p := Nat.dvd_antisymm hu_dvd_p hp_dvd_u
  have hvq : v = q := Nat.dvd_antisymm hv_dvd_q hq_dvd_v
  have max_mul_right : ∀ x y z : ℕ, max (x * z) (y * z) = max x y * z := fun x y z => by
    rcases le_total x y with hxy | hyx
    · rw [max_eq_right hxy, max_eq_right (Nat.mul_le_mul_right z hxy)]
    · rw [max_eq_left hyx, max_eq_left (Nat.mul_le_mul_right z hyx)]
  have hmax_ab : max a b / g = max u v := by
    rw [ha_eq, hb_eq, max_mul_right u v g, Nat.mul_div_cancel _ hg]
  have hmax_cd : max c d / h = max p q := by
    rw [hc_eq, hd_eq, max_mul_right p q h, Nat.mul_div_cancel _ hh]
  rw [hmax_ab, hmax_cd, hup, hvq]

/-- Any two points on the same line through `a` determine the same primitive step size. -/
theorem stepSize_eq_of_det_zero {a b c : Point} (hab : a ≠ b) (hac : a ≠ c)
    (hdet : det a b c = 0) : stepSize a b = stepSize a c := by
  unfold stepSize directionSize PrimitiveLineDivisors.displacementGCD
  change max (b.1 - a.1).natAbs (b.2 - a.2).natAbs / Int.gcd (b.1 - a.1) (b.2 - a.2) =
    max (c.1 - a.1).natAbs (c.2 - a.2).natAbs / Int.gcd (c.1 - a.1) (c.2 - a.2)
  have hcross := natAbs_mul_eq_of_det_zero hdet
  have hab_pos : 0 < (b.1 - a.1).natAbs ∨ 0 < (b.2 - a.2).natAbs := by
    by_contra hnone
    push Not at hnone
    have h1 : b.1 - a.1 = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hnone.1)
    have h2 : b.2 - a.2 = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hnone.2)
    exact hab (Prod.ext (sub_eq_zero.mp h1).symm (sub_eq_zero.mp h2).symm)
  have hac_pos : 0 < (c.1 - a.1).natAbs ∨ 0 < (c.2 - a.2).natAbs := by
    by_contra hnone
    push Not at hnone
    have h1 : c.1 - a.1 = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hnone.1)
    have h2 : c.2 - a.2 = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hnone.2)
    exact hac (Prod.ext (sub_eq_zero.mp h1).symm (sub_eq_zero.mp h2).symm)
  exact primitive_max_eq_of_cross hab_pos hac_pos hcross

end GeometryStepSize

section GammaRoundLawBridge

/-- Conditional sampling probabilities on `sc.grid` as used by `roundLaw`. -/
noncomputable def roundProbs (sc : Schedule) (t : ℕ) (s : State) (w : sc.grid) : ℝ :=
  sampling sc t s w.val

theorem roundLaw_eq_law (sc : Schedule) (t : ℕ) (s : State) :
    roundLaw sc t s = law (roundProbs sc t s) :=
  rfl

theorem roundProbs_nonneg (sc : Schedule) (t : ℕ) (s : State)
    (hinc : 0 ≤ sc.increment t) (hshort : ∀ v, 0 ≤ sc.shortSurvival t v)
    (hlong : ∀ v, 0 ≤ s.longSurvival v) (w : sc.grid) :
    0 ≤ roundProbs sc t s w :=
  sampling_nonneg sc t s w.val hinc (hshort w.val) (hlong w.val)

theorem roundProbs_le_one (sc : Schedule) (t : ℕ) (s : State) (w : sc.grid) :
    roundProbs sc t s w ≤ 1 :=
  sampling_le_one sc t s w.val

theorem roundLaw_weighted_chernoff (sc : Schedule) (t : ℕ) (s : State)
    (c : sc.grid → ℝ) (wMax μ₀ threshold : ℝ)
    (hinc : 0 ≤ sc.increment t) (hshort : ∀ v, 0 ≤ sc.shortSurvival t v)
    (hlong : ∀ v, 0 ≤ s.longSurvival v)
    (hc0 : ∀ i, 0 ≤ c i) (hc_le : ∀ i, c i ≤ wMax)
    (hw : 0 < wMax) (hμ₀ : 0 < μ₀) (hμ_lt : μ₀ ≤ threshold)
    (hmean : ∑ i : sc.grid, roundProbs sc t s i * c i ≤ μ₀) :
    (∑ bits : sc.grid → Bool, roundLaw sc t s bits *
      (if threshold ≤ score c bits then (1 : ℝ) else 0)) ≤
      (Real.exp 1 * μ₀ / threshold) ^ (threshold / wMax) := by
  rw [roundLaw_eq_law]
  exact weighted_chernoff_tail (roundProbs sc t s) c wMax μ₀ threshold
    (roundProbs_nonneg sc t s hinc hshort hlong) (roundProbs_le_one sc t s)
    hc0 hc_le hw hμ₀ hμ_lt hmean

theorem roundLaw_quad_score_tail (sc : Schedule) (t : ℕ) (s : State)
    (A : sc.grid → sc.grid → ℝ) (E0 E1 E2 threshold : ℝ) (m : ℕ)
    (hinc : 0 ≤ sc.increment t) (hshort : ∀ v, 0 ≤ sc.shortSurvival t v)
    (hlong : ∀ v, 0 ≤ s.longSurvival v)
    (hA0 : ∀ u v, 0 ≤ A u v) (hdiag : ∀ u, A u u = 0)
    (hE2 : ∀ u v, A u v ≤ E2)
    (hrow : ∀ u, ∑ v, roundProbs sc t s v * A u v ≤ E1)
    (hcol : ∀ v, ∑ u, roundProbs sc t s u * A u v ≤ E1)
    (htot : ∑ u, ∑ v, roundProbs sc t s u * roundProbs sc t s v * A u v ≤ E0)
    (hthresh : 0 < threshold) :
    (∑ bits : sc.grid → Bool, roundLaw sc t s bits *
      (if threshold ≤ quadScore A bits then (1 : ℝ) else 0)) ≤
      (((2 * (m : ℝ)) ^ 2 * max E0 (max E1 E2)) / threshold) ^ m := by
  rw [roundLaw_eq_law]
  exact quad_score_tail (roundProbs sc t s) A E0 E1 E2 threshold m
    (roundProbs_nonneg sc t s hinc hshort hlong) (roundProbs_le_one sc t s)
    hA0 hdiag hE2 hrow hcol htot hthresh

end GammaRoundLawBridge

section GammaEventsDefinitions

/-- The open vertices of the target rectangle, which can be a future stage. -/
noncomputable def openInRectangle (sc : Schedule) (s : State) (rect : Finset Point) : Finset Point := by
  classical
  exact (sc.grid ∩ rect).filter (OpenFlipWitness.IsOpen (s.raw : Set Point))

theorem mem_openInRectangle (sc : Schedule) (s : State) (rect : Finset Point) (v : Point) :
    v ∈ openInRectangle sc s rect ↔
      v ∈ sc.grid ∧ v ∈ rect ∧ OpenFlipWitness.IsOpen (s.raw : Set Point) v := by
  classical
  simp [openInRectangle, and_assoc]

theorem openInRectangle_current (sc : Schedule) (t : ℕ) (s : State) :
    openInRectangle sc s (sc.rectangle t) = candidates sc t s := rfl

/-- Event 2 weight at coordinate `w'` for vertex `x`:
sum of sampling probabilities along `L(x, w') \ {x, w'}` inside `candidates`. -/
noncomputable def event2Weight (sc : Schedule) (t : ℕ) (s : State) (x : Point)
    (w' : sc.grid) : ℝ :=
  if w'.val ∈ candidates sc t s ∧ w'.val ≠ x then
    ∑ u ∈ (candidates sc t s).filter (fun u => u ≠ x ∧ u ≠ w'.val ∧ det x w'.val u = 0),
      sampling sc t s u
  else 0

/-- Event 3 weight at coordinate `z'` for vertex `v` and target rectangle `R_s`:
sum of `1 / (n Z(u))` along `(L(v, z') \ {v, z'}) ∩ O_{t-1} ∩ R_s`. -/
noncomputable def event3Weight (sc : Schedule) (t : ℕ) (s : State) (v : Point)
    (R_s : Finset Point) (z' : sc.grid) : ℝ :=
  if z'.val ∈ candidates sc t s ∧ z'.val ≠ v then
    ∑ u ∈ (openInRectangle sc s R_s).filter (fun u => u ≠ v ∧ u ≠ z'.val ∧ det v z'.val u = 0),
      1 / ((sc.side : ℝ) * compensator sc t s u)
  else 0

/-- Active long-line neighborhood `N_t^{(> a_*)}(v; R_s)`. -/
noncomputable def activeLongNeighborhood (sc : Schedule) (_t : ℕ) (s : State)
    (aStar : ℕ) (v : Point) (R_s : Finset Point) : Finset Point :=
  (openInRectangle sc s R_s).filter fun w =>
    w ≠ v ∧ aStar < stepSize v w ∧ (witnesses s v w).card = 1

/-- Event 4 weight at coordinate `z'` for `(v, z, R_s)`. -/
noncomputable def event4Weight (sc : Schedule) (t : ℕ) (s : State)
    (aStar : ℕ) (v : Point) (R_s : Finset Point) (z : Point) (z' : sc.grid) : ℝ :=
  if z'.val ∈ candidates sc t s ∧ z'.val ≠ z then
    ∑ w ∈ (activeLongNeighborhood sc t s aStar v R_s).filter
        (fun w => w ≠ z ∧ w ≠ z'.val ∧ det z z'.val w = 0),
      1 / ((sc.side : ℝ) * compensator sc t s w)
  else 0

/-- Active neighborhood `N_t(z; R_s)` (all line step sizes). -/
noncomputable def activeNeighborhood (sc : Schedule) (_t : ℕ) (s : State)
    (z : Point) (R_s : Finset Point) : Finset Point :=
  (openInRectangle sc s R_s).filter fun w =>
    w ≠ z ∧ (witnesses s z w).card = 1

/-- Event 5a (`J_1`) weight at coordinate `u` for `(v, z, R_s)`. -/
noncomputable def event5aWeight (sc : Schedule) (t : ℕ) (s : State)
    (aStar : ℕ) (v z : Point) (R_s : Finset Point) (u : sc.grid) : ℝ :=
  if u.val ∈ candidates sc t s ∧ u.val ≠ v ∧ u.val ≠ z ∧ aStar < stepSize v u.val then
    ∑ w ∈ (activeNeighborhood sc t s z R_s).filter
        (fun w => w ≠ v ∧ w ≠ u.val ∧ det v u.val w = 0),
      1 / ((sc.side : ℝ) * compensator sc t s w)
  else 0

/-- Event 5b (`N_med^fresh`) weight at coordinate `z'` for `z`. -/
noncomputable def event5bWeight (sc : Schedule) (t : ℕ) (s : State)
    (aStar : ℕ) (z : Point) (z' : sc.grid) : ℝ :=
  if z'.val ∈ candidates sc t s ∧ z'.val ≠ z ∧ stepSize z z'.val ≤ aStar then 1 else 0

/-- Event 6 (`F_nc`) strictly off-diagonal matrix on `sc.grid` for `(v, z, R_s)`. -/
noncomputable def event6Matrix (sc : Schedule) (t : ℕ) (s : State)
    (aStar : ℕ) (v z : Point) (R_s : Finset Point) (u z' : sc.grid) : ℝ :=
  if u.val ∈ candidates sc t s ∧ z'.val ∈ candidates sc t s ∧
      u.val ≠ z'.val ∧ u.val ≠ v ∧ u.val ≠ z ∧ z'.val ≠ v ∧ z'.val ≠ z ∧
      aStar < stepSize v u.val ∧ aStar < stepSize z z'.val ∧
      det v u.val z'.val ≠ 0 then
    ∑ w ∈ (openInRectangle sc s R_s).filter (fun w =>
        w ≠ v ∧ w ≠ u.val ∧ w ≠ z ∧ w ≠ z'.val ∧
        det v u.val w = 0 ∧ det z z'.val w = 0),
      1 / ((sc.side : ℝ) * compensator sc t s w)
  else 0

theorem event2Weight_nonneg (sc : Schedule) (t : ℕ) (s : State) (x : Point)
    (hinc : 0 ≤ sc.increment t) (hshort : ∀ v, 0 ≤ sc.shortSurvival t v)
    (hlong : ∀ v, 0 ≤ s.longSurvival v) (w' : sc.grid) :
    0 ≤ event2Weight sc t s x w' := by
  unfold event2Weight
  split_ifs
  · exact Finset.sum_nonneg fun u _ => sampling_nonneg sc t s u hinc (hshort u) (hlong u)
  · exact le_rfl

theorem event3Weight_nonneg (sc : Schedule) (t : ℕ) (s : State) (v : Point)
    (R_s : Finset Point) (hshort : ∀ w, 0 ≤ sc.shortSurvival t w)
    (hlong : ∀ w, 0 ≤ s.longSurvival w) (z' : sc.grid) :
    0 ≤ event3Weight sc t s v R_s z' := by
  unfold event3Weight
  split_ifs
  · exact Finset.sum_nonneg fun u _ =>
      div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hshort u) (hlong u)))
  · exact le_rfl

theorem event4Weight_nonneg (sc : Schedule) (t : ℕ) (s : State) (aStar : ℕ)
    (v : Point) (R_s : Finset Point) (z : Point)
    (hshort : ∀ w, 0 ≤ sc.shortSurvival t w) (hlong : ∀ w, 0 ≤ s.longSurvival w)
    (z' : sc.grid) :
    0 ≤ event4Weight sc t s aStar v R_s z z' := by
  unfold event4Weight
  split_ifs
  · exact Finset.sum_nonneg fun w _ =>
      div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hshort w) (hlong w)))
  · exact le_rfl

theorem event5aWeight_nonneg (sc : Schedule) (t : ℕ) (s : State) (aStar : ℕ)
    (v z : Point) (R_s : Finset Point)
    (hshort : ∀ w, 0 ≤ sc.shortSurvival t w) (hlong : ∀ w, 0 ≤ s.longSurvival w)
    (u : sc.grid) :
    0 ≤ event5aWeight sc t s aStar v z R_s u := by
  unfold event5aWeight
  split_ifs
  · exact Finset.sum_nonneg fun w _ =>
      div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hshort w) (hlong w)))
  · exact le_rfl

theorem event5bWeight_nonneg (sc : Schedule) (t : ℕ) (s : State) (aStar : ℕ)
    (z : Point) (z' : sc.grid) :
    0 ≤ event5bWeight sc t s aStar z z' := by
  unfold event5bWeight
  split_ifs <;> norm_num

theorem event6Matrix_nonneg (sc : Schedule) (t : ℕ) (s : State) (aStar : ℕ)
    (v z : Point) (R_s : Finset Point)
    (hshort : ∀ w, 0 ≤ sc.shortSurvival t w) (hlong : ∀ w, 0 ≤ s.longSurvival w)
    (u z' : sc.grid) :
    0 ≤ event6Matrix sc t s aStar v z R_s u z' := by
  unfold event6Matrix
  split_ifs
  · exact Finset.sum_nonneg fun w _ =>
      div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hshort w) (hlong w)))
  · exact le_rfl

theorem event6Matrix_diag (sc : Schedule) (t : ℕ) (s : State) (aStar : ℕ)
    (v z : Point) (R_s : Finset Point) (u : sc.grid) :
    event6Matrix sc t s aStar v z R_s u u = 0 := by
  unfold event6Matrix
  simp

/-- Each `event6Matrix` entry has at most one intersection witness `w`, giving the `E2` cap. -/
theorem event6Matrix_le (sc : Schedule) (t : ℕ) (s : State) (aStar : ℕ)
    (v z : Point) (R_s : Finset Point) (E2 : ℝ) (hE2_nn : 0 ≤ E2)
    (hinv : ∀ w ∈ openInRectangle sc s R_s, 1 / ((sc.side : ℝ) * compensator sc t s w) ≤ E2)
    (u z' : sc.grid) :
    event6Matrix sc t s aStar v z R_s u z' ≤ E2 := by
  unfold event6Matrix
  split_ifs with hcond
  · rcases hcond with ⟨_, _, _, huv, _, _, hzz, _, _, hnot⟩
    let S := (openInRectangle sc s R_s).filter (fun w =>
      w ≠ v ∧ w ≠ u.val ∧ w ≠ z ∧ w ≠ z'.val ∧ det v u.val w = 0 ∧ det z z'.val w = 0)
    have hcard : S.card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro w1 hw1 w2 hw2
      have h1 := (Finset.mem_filter.mp hw1).2
      have h2 := (Finset.mem_filter.mp hw2).2
      exact inter_line_unique huv.symm hzz.symm hnot h1.2.2.2.2.1 h1.2.2.2.2.2
        h2.2.2.2.2.1 h2.2.2.2.2.2
    calc
      ∑ w ∈ S, 1 / ((sc.side : ℝ) * compensator sc t s w)
          ≤ ∑ _w ∈ S, E2 := Finset.sum_le_sum fun w hw => hinv w (Finset.mem_filter.mp hw).1
      _ = (S.card : ℝ) * E2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * E2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hE2_nn
      _ = E2 := one_mul E2
  · exact hE2_nn

end GammaEventsDefinitions

section Event6RowColTot

private theorem sum_filter_ite_eq_sum {α : Type*} [DecidableEq α] (S : Finset α)
    (P : α → Prop) [DecidablePred P] (f : α → ℝ) :
    (∑ x ∈ S.filter P, f x) = ∑ x ∈ S, if P x then f x else 0 :=
  Finset.sum_filter P f

/-- Helper swapping the double sum over `(z', w)` in the Event 6 row sum `∑ z', p(z') A_{u, z'}`. -/
theorem event6Matrix_row_sum_le (sc : Schedule) (t : ℕ) (s : State) (aStar : ℕ)
    (v z : Point) (R_s : Finset Point)
    (hinc : 0 ≤ sc.increment t) (hshort : ∀ w, 0 ≤ sc.shortSurvival t w)
    (hlong : ∀ w, 0 ≤ s.longSurvival w)
    {C_v C_z : ℝ} (hCv_nn : 0 ≤ C_v) (hCz_nn : 0 ≤ C_z)
    (hG2_u : ∀ u0 ∈ candidates sc t s, u0 ≠ v → aStar < stepSize v u0 →
      (∑ w ∈ (openInRectangle sc s R_s).filter (fun w => w ≠ v ∧ w ≠ u0 ∧ det v u0 w = 0),
        1 / ((sc.side : ℝ) * compensator sc t s w)) ≤ C_v)
    (hG2_z : ∀ w ∈ openInRectangle sc s R_s, w ≠ z → aStar < stepSize z w →
      (∑ z' ∈ (candidates sc t s).filter (fun z' => z' ≠ z ∧ z' ≠ w ∧ det z w z' = 0),
        sampling sc t s z') ≤ C_z)
    (u : sc.grid) :
    (∑ z' : sc.grid, roundProbs sc t s z' * event6Matrix sc t s aStar v z R_s u z') ≤
      C_v * C_z := by
  by_cases hu : u.val ∈ candidates sc t s ∧ u.val ≠ v ∧ aStar < stepSize v u.val
  · rcases hu with ⟨huC, huv, huStep⟩
    let candR := openInRectangle sc s R_s
    let Lvu := candR.filter (fun w => w ≠ v ∧ w ≠ u.val ∧ det v u.val w = 0)
    have hZ_nn : ∀ w, 0 ≤ 1 / ((sc.side : ℝ) * compensator sc t s w) := fun w =>
      div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hshort w) (hlong w)))
    have hp_nn : ∀ x, 0 ≤ sampling sc t s x := fun x => sampling_nonneg sc t s x hinc (hshort x) (hlong x)
    have hterm : ∀ z' : sc.grid,
        roundProbs sc t s z' * event6Matrix sc t s aStar v z R_s u z' ≤
          ∑ w ∈ Lvu,
            if w ≠ z ∧ z'.val ∈ candidates sc t s ∧ z'.val ≠ z ∧ z'.val ≠ w ∧
                aStar < stepSize z z'.val ∧ det z w z'.val = 0 then
              sampling sc t s z'.val * (1 / ((sc.side : ℝ) * compensator sc t s w))
            else 0 := by
      intro z'
      unfold roundProbs event6Matrix
      split_ifs with hcond
      · rcases hcond with ⟨_, hz'C, _, _, _, _, hz'z, _, hz'Step, _⟩
        rw [Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => mul_nonneg (hp_nn _) (hZ_nn _))
        intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hwCR, hwv, hwu, hwz, hwz', hvuw, hzzw⟩
        have hwLvu : w ∈ Lvu := Finset.mem_filter.mpr ⟨hwCR, hwv, hwu, hvuw⟩
        have hzwz : det z w z'.val = 0 :=
          (det_collinear_trans hz'z.symm hwz.symm (det_self_left z z'.val) hzzw).mpr
            (det_self_right z z'.val)
        exact Finset.mem_filter.mpr ⟨hwLvu, hwz, hz'C, hz'z, hwz'.symm, hz'Step, hzwz⟩
      · rw [mul_zero]
        exact Finset.sum_nonneg fun w _ => by
          split_ifs
          · exact mul_nonneg (hp_nn _) (hZ_nn _)
          · exact le_rfl
    calc
      (∑ z' : sc.grid, roundProbs sc t s z' * event6Matrix sc t s aStar v z R_s u z')
          ≤ ∑ z' : sc.grid, ∑ w ∈ Lvu,
              if w ≠ z ∧ z'.val ∈ candidates sc t s ∧ z'.val ≠ z ∧ z'.val ≠ w ∧
                  aStar < stepSize z z'.val ∧ det z w z'.val = 0 then
                sampling sc t s z'.val * (1 / ((sc.side : ℝ) * compensator sc t s w))
              else 0 := Finset.sum_le_sum fun z' _ => hterm z'
      _ = ∑ w ∈ Lvu, ∑ z' : sc.grid,
              if w ≠ z ∧ z'.val ∈ candidates sc t s ∧ z'.val ≠ z ∧ z'.val ≠ w ∧
                  aStar < stepSize z z'.val ∧ det z w z'.val = 0 then
                sampling sc t s z'.val * (1 / ((sc.side : ℝ) * compensator sc t s w))
              else 0 := Finset.sum_comm
      _ ≤ ∑ w ∈ Lvu, (1 / ((sc.side : ℝ) * compensator sc t s w)) * C_z := by
          apply Finset.sum_le_sum
          intro w hw
          have hwCR : w ∈ candR := (Finset.mem_filter.mp hw).1
          by_cases hwz : w = z
          · have hzero : (∑ z' : sc.grid,
                if w ≠ z ∧ z'.val ∈ candidates sc t s ∧ z'.val ≠ z ∧ z'.val ≠ w ∧
                    aStar < stepSize z z'.val ∧ det z w z'.val = 0 then
                  sampling sc t s z'.val * (1 / ((sc.side : ℝ) * compensator sc t s w))
                else 0) = 0 := by
              simp [hwz]
            rw [hzero]
            exact mul_nonneg (hZ_nn w) hCz_nn
          · by_cases hstep : aStar < stepSize z w
            · let Lzw := (candidates sc t s).filter (fun z' => z' ≠ z ∧ z' ≠ w ∧ det z w z' = 0)
              have hsum_z' : (∑ z' : sc.grid,
                  if w ≠ z ∧ z'.val ∈ candidates sc t s ∧ z'.val ≠ z ∧ z'.val ≠ w ∧
                      aStar < stepSize z z'.val ∧ det z w z'.val = 0 then
                    sampling sc t s z'.val * (1 / ((sc.side : ℝ) * compensator sc t s w))
                  else 0) ≤
                  ∑ z' ∈ Lzw, sampling sc t s z' * (1 / ((sc.side : ℝ) * compensator sc t s w)) := by
                calc
                  _ ≤ ∑ z' : sc.grid,
                        if z'.val ∈ Lzw then
                          sampling sc t s z'.val * (1 / ((sc.side : ℝ) * compensator sc t s w))
                        else 0 := by
                      apply Finset.sum_le_sum
                      intro z' _
                      split_ifs with h1 h2 h2
                      · exact le_rfl
                      · exfalso
                        apply h2
                        exact Finset.mem_filter.mpr ⟨h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.2⟩
                      · exact mul_nonneg (hp_nn z'.val) (hZ_nn w)
                      · exact le_rfl
                  _ = ∑ z' ∈ sc.grid,
                        if z' ∈ Lzw then
                          sampling sc t s z' * (1 / ((sc.side : ℝ) * compensator sc t s w))
                        else 0 := by
                      rw [Finset.univ_eq_attach, Finset.sum_attach sc.grid
                        (fun z' => if z' ∈ Lzw then sampling sc t s z' * (1 / ((sc.side : ℝ) * compensator sc t s w)) else 0)]
                  _ = ∑ z' ∈ Lzw, sampling sc t s z' * (1 / ((sc.side : ℝ) * compensator sc t s w)) := by
                      rw [← sum_filter_ite_eq_sum sc.grid (· ∈ Lzw)]
                      congr 1
                      ext z'
                      simp only [Finset.mem_filter]
                      exact ⟨And.right, fun hz' =>
                        ⟨((mem_candidates_iff sc t s z').mp (Finset.mem_filter.mp hz').1).1, hz'⟩⟩
              refine hsum_z'.trans ?_
              rw [← Finset.sum_mul, mul_comm]
              exact mul_le_mul_of_nonneg_left (hG2_z w hwCR hwz hstep) (hZ_nn w)
            · have hzero : ∀ z' : sc.grid,
                  (if w ≠ z ∧ z'.val ∈ candidates sc t s ∧ z'.val ≠ z ∧ z'.val ≠ w ∧
                      aStar < stepSize z z'.val ∧ det z w z'.val = 0 then
                    sampling sc t s z'.val * (1 / ((sc.side : ℝ) * compensator sc t s w))
                  else 0) = 0 := by
                intro z'
                split_ifs with h1
                · exfalso
                  have heq : stepSize z w = stepSize z z'.val :=
                    stepSize_eq_of_det_zero (Ne.symm hwz) h1.2.2.1.symm h1.2.2.2.2.2
                  exact hstep (heq ▸ h1.2.2.2.2.1)
                · rfl
              simp only [hzero, Finset.sum_const_zero]
              exact mul_nonneg (hZ_nn w) hCz_nn
      _ = (∑ w ∈ Lvu, 1 / ((sc.side : ℝ) * compensator sc t s w)) * C_z := by rw [← Finset.sum_mul]
      _ ≤ C_v * C_z := mul_le_mul_of_nonneg_right (hG2_u u.val huC huv huStep) hCz_nn
  · have hzero : ∀ z' : sc.grid, event6Matrix sc t s aStar v z R_s u z' = 0 := by
      intro z'
      unfold event6Matrix
      split_ifs with h
      · exact (hu ⟨h.1, h.2.2.2.1, h.2.2.2.2.2.2.2.1⟩).elim
      · rfl
    simp [hzero]
    exact mul_nonneg hCv_nn hCz_nn

/-- Symmetric Event 6 column sum `∑ u, p(u) A_{u, z'}`. -/
theorem event6Matrix_col_sum_le (sc : Schedule) (t : ℕ) (s : State) (aStar : ℕ)
    (v z : Point) (R_s : Finset Point)
    (hinc : 0 ≤ sc.increment t) (hshort : ∀ w, 0 ≤ sc.shortSurvival t w)
    (hlong : ∀ w, 0 ≤ s.longSurvival w)
    {C_z C_v : ℝ} (hCz_nn : 0 ≤ C_z) (hCv_nn : 0 ≤ C_v)
    (hG2_z' : ∀ z0 ∈ candidates sc t s, z0 ≠ z → aStar < stepSize z z0 →
      (∑ w ∈ (openInRectangle sc s R_s).filter (fun w => w ≠ z ∧ w ≠ z0 ∧ det z z0 w = 0),
        1 / ((sc.side : ℝ) * compensator sc t s w)) ≤ C_z)
    (hG2_v : ∀ w ∈ openInRectangle sc s R_s, w ≠ v → aStar < stepSize v w →
      (∑ u ∈ (candidates sc t s).filter (fun u => u ≠ v ∧ u ≠ w ∧ det v w u = 0),
        sampling sc t s u) ≤ C_v)
    (z' : sc.grid) :
    (∑ u : sc.grid, roundProbs sc t s u * event6Matrix sc t s aStar v z R_s u z') ≤
      C_z * C_v := by
  by_cases hz' : z'.val ∈ candidates sc t s ∧ z'.val ≠ z ∧ aStar < stepSize z z'.val
  · rcases hz' with ⟨hz'C, hzz, hz'Step⟩
    let candR := openInRectangle sc s R_s
    let Lzz := candR.filter (fun w => w ≠ z ∧ w ≠ z'.val ∧ det z z'.val w = 0)
    have hZ_nn : ∀ w, 0 ≤ 1 / ((sc.side : ℝ) * compensator sc t s w) := fun w =>
      div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hshort w) (hlong w)))
    have hp_nn : ∀ x, 0 ≤ sampling sc t s x := fun x => sampling_nonneg sc t s x hinc (hshort x) (hlong x)
    have hterm : ∀ u : sc.grid,
        roundProbs sc t s u * event6Matrix sc t s aStar v z R_s u z' ≤
          ∑ w ∈ Lzz,
            if w ≠ v ∧ u.val ∈ candidates sc t s ∧ u.val ≠ v ∧ u.val ≠ w ∧
                aStar < stepSize v u.val ∧ det v w u.val = 0 then
              sampling sc t s u.val * (1 / ((sc.side : ℝ) * compensator sc t s w))
            else 0 := by
      intro u
      unfold roundProbs event6Matrix
      split_ifs with hcond
      · rcases hcond with ⟨huC, _, _, huv, _, _, _, huStep, _, _⟩
        rw [Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => mul_nonneg (hp_nn _) (hZ_nn _))
        intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hwCR, hwv, hwu, hwz, hwz', hvuw, hzzw⟩
        have hwLzz : w ∈ Lzz := Finset.mem_filter.mpr ⟨hwCR, hwz, hwz', hzzw⟩
        have hvwu : det v w u.val = 0 :=
          (det_collinear_trans huv.symm hwv.symm (det_self_left v u.val) hvuw).mpr
            (det_self_right v u.val)
        exact Finset.mem_filter.mpr ⟨hwLzz, hwv, huC, huv, hwu.symm, huStep, hvwu⟩
      · rw [mul_zero]
        exact Finset.sum_nonneg fun w _ => by
          split_ifs
          · exact mul_nonneg (hp_nn _) (hZ_nn _)
          · exact le_rfl
    calc
      (∑ u : sc.grid, roundProbs sc t s u * event6Matrix sc t s aStar v z R_s u z')
          ≤ ∑ u : sc.grid, ∑ w ∈ Lzz,
              if w ≠ v ∧ u.val ∈ candidates sc t s ∧ u.val ≠ v ∧ u.val ≠ w ∧
                  aStar < stepSize v u.val ∧ det v w u.val = 0 then
                sampling sc t s u.val * (1 / ((sc.side : ℝ) * compensator sc t s w))
              else 0 := Finset.sum_le_sum fun u _ => hterm u
      _ = ∑ w ∈ Lzz, ∑ u : sc.grid,
              if w ≠ v ∧ u.val ∈ candidates sc t s ∧ u.val ≠ v ∧ u.val ≠ w ∧
                  aStar < stepSize v u.val ∧ det v w u.val = 0 then
                sampling sc t s u.val * (1 / ((sc.side : ℝ) * compensator sc t s w))
              else 0 := Finset.sum_comm
      _ ≤ ∑ w ∈ Lzz, (1 / ((sc.side : ℝ) * compensator sc t s w)) * C_v := by
          apply Finset.sum_le_sum
          intro w hw
          have hwCR : w ∈ candR := (Finset.mem_filter.mp hw).1
          by_cases hwv : w = v
          · have hzero : (∑ u : sc.grid,
                if w ≠ v ∧ u.val ∈ candidates sc t s ∧ u.val ≠ v ∧ u.val ≠ w ∧
                    aStar < stepSize v u.val ∧ det v w u.val = 0 then
                  sampling sc t s u.val * (1 / ((sc.side : ℝ) * compensator sc t s w))
                else 0) = 0 := by
              simp [hwv]
            rw [hzero]
            exact mul_nonneg (hZ_nn w) hCv_nn
          · by_cases hstep : aStar < stepSize v w
            · let Lvw := (candidates sc t s).filter (fun u => u ≠ v ∧ u ≠ w ∧ det v w u = 0)
              have hsum_u : (∑ u : sc.grid,
                  if w ≠ v ∧ u.val ∈ candidates sc t s ∧ u.val ≠ v ∧ u.val ≠ w ∧
                      aStar < stepSize v u.val ∧ det v w u.val = 0 then
                    sampling sc t s u.val * (1 / ((sc.side : ℝ) * compensator sc t s w))
                  else 0) ≤
                  ∑ u ∈ Lvw, sampling sc t s u * (1 / ((sc.side : ℝ) * compensator sc t s w)) := by
                calc
                  _ ≤ ∑ u : sc.grid,
                        if u.val ∈ Lvw then
                          sampling sc t s u.val * (1 / ((sc.side : ℝ) * compensator sc t s w))
                        else 0 := by
                      apply Finset.sum_le_sum
                      intro u _
                      split_ifs with h1 h2 h2
                      · exact le_rfl
                      · exfalso
                        apply h2
                        exact Finset.mem_filter.mpr ⟨h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.2⟩
                      · exact mul_nonneg (hp_nn u.val) (hZ_nn w)
                      · exact le_rfl
                  _ = ∑ u ∈ sc.grid,
                        if u ∈ Lvw then
                          sampling sc t s u * (1 / ((sc.side : ℝ) * compensator sc t s w))
                        else 0 := by
                      rw [Finset.univ_eq_attach, Finset.sum_attach sc.grid
                        (fun u => if u ∈ Lvw then sampling sc t s u * (1 / ((sc.side : ℝ) * compensator sc t s w)) else 0)]
                  _ = ∑ u ∈ Lvw, sampling sc t s u * (1 / ((sc.side : ℝ) * compensator sc t s w)) := by
                      rw [← sum_filter_ite_eq_sum sc.grid (· ∈ Lvw)]
                      congr 1
                      ext u
                      simp only [Finset.mem_filter]
                      exact ⟨And.right, fun hu' =>
                        ⟨((mem_candidates_iff sc t s u).mp (Finset.mem_filter.mp hu').1).1, hu'⟩⟩
              refine hsum_u.trans ?_
              rw [← Finset.sum_mul, mul_comm]
              exact mul_le_mul_of_nonneg_left (hG2_v w hwCR hwv hstep) (hZ_nn w)
            · have hzero : ∀ u : sc.grid,
                  (if w ≠ v ∧ u.val ∈ candidates sc t s ∧ u.val ≠ v ∧ u.val ≠ w ∧
                      aStar < stepSize v u.val ∧ det v w u.val = 0 then
                    sampling sc t s u.val * (1 / ((sc.side : ℝ) * compensator sc t s w))
                  else 0) = 0 := by
                intro u
                split_ifs with h1
                · exfalso
                  have heq : stepSize v w = stepSize v u.val :=
                    stepSize_eq_of_det_zero (Ne.symm hwv) h1.2.2.1.symm h1.2.2.2.2.2
                  exact hstep (heq ▸ h1.2.2.2.2.1)
                · rfl
              simp only [hzero, Finset.sum_const_zero]
              exact mul_nonneg (hZ_nn w) hCv_nn
      _ = (∑ w ∈ Lzz, 1 / ((sc.side : ℝ) * compensator sc t s w)) * C_v := by rw [← Finset.sum_mul]
      _ ≤ C_z * C_v := mul_le_mul_of_nonneg_right (hG2_z' z'.val hz'C hzz hz'Step) hCv_nn
  · have hzero : ∀ u : sc.grid, event6Matrix sc t s aStar v z R_s u z' = 0 := by
      intro u
      unfold event6Matrix
      split_ifs with h
      · exact (hz' ⟨h.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩).elim
      · rfl
    simp [hzero]
    exact mul_nonneg hCz_nn hCv_nn

/-- Event 6 total expectation bound `E0` from `hG2_z` and the `(G4)` codegree cap `Q_v`. -/
theorem event6Matrix_tot_sum_le (sc : Schedule) (t : ℕ) (s : State) (aStar : ℕ)
    (v z : Point) (R_s : Finset Point)
    (hinc : 0 ≤ sc.increment t) (hshort : ∀ w, 0 ≤ sc.shortSurvival t w)
    (hlong : ∀ w, 0 ≤ s.longSurvival w)
    {C_z Q_v : ℝ} (hCz_nn : 0 ≤ C_z)
    (hG2_z : ∀ w ∈ openInRectangle sc s R_s, w ≠ z → aStar < stepSize z w →
      (∑ z' ∈ (candidates sc t s).filter (fun z' => z' ≠ z ∧ z' ≠ w ∧ det z w z' = 0),
        sampling sc t s z') ≤ C_z)
    (hQ : (∑ w ∈ (openInRectangle sc s R_s).filter (fun w => w ≠ v ∧ aStar < stepSize v w),
        (1 / ((sc.side : ℝ) * compensator sc t s w)) *
          ∑ u ∈ (candidates sc t s).filter (fun u => u ≠ v ∧ u ≠ w ∧ det v w u = 0),
            sampling sc t s u) ≤ Q_v) :
    (∑ u : sc.grid, ∑ z' : sc.grid,
        roundProbs sc t s u * roundProbs sc t s z' * event6Matrix sc t s aStar v z R_s u z') ≤
      Q_v * C_z := by
  let candR := openInRectangle sc s R_s
  let Wset := candR.filter (fun w => w ≠ v ∧ aStar < stepSize v w)
  have hZ_nn : ∀ w, 0 ≤ 1 / ((sc.side : ℝ) * compensator sc t s w) := fun w =>
    div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hshort w) (hlong w)))
  have hp_nn : ∀ x, 0 ≤ sampling sc t s x := fun x => sampling_nonneg sc t s x hinc (hshort x) (hlong x)
  have hterm : ∀ u z' : sc.grid,
      roundProbs sc t s u * roundProbs sc t s z' * event6Matrix sc t s aStar v z R_s u z' ≤
        ∑ w ∈ Wset,
          if w ≠ z ∧ u.val ∈ candidates sc t s ∧ u.val ≠ v ∧ u.val ≠ w ∧
              z'.val ∈ candidates sc t s ∧ z'.val ≠ z ∧ z'.val ≠ w ∧
              aStar < stepSize z z'.val ∧ det v w u.val = 0 ∧ det z w z'.val = 0 then
            (1 / ((sc.side : ℝ) * compensator sc t s w)) *
              (sampling sc t s u.val * sampling sc t s z'.val)
          else 0 := by
    intro u z'
    unfold roundProbs event6Matrix
    split_ifs with hcond
    · rcases hcond with ⟨huC, hz'C, _, huv, _, _, hz'z, huStep, hz'Step, _⟩
      rw [Finset.mul_sum, ← Finset.sum_filter]
      have hcomm_sum :
          (∑ x ∈ (candR.filter (fun w => w ≠ v ∧ w ≠ u.val ∧ w ≠ z ∧ w ≠ z'.val ∧
              det v u.val w = 0 ∧ det z z'.val w = 0)),
            (sampling sc t s u.val * sampling sc t s z'.val) *
              (1 / ((sc.side : ℝ) * compensator sc t s x))) =
          ∑ x ∈ (candR.filter (fun w => w ≠ v ∧ w ≠ u.val ∧ w ≠ z ∧ w ≠ z'.val ∧
              det v u.val w = 0 ∧ det z z'.val w = 0)),
            (1 / ((sc.side : ℝ) * compensator sc t s x)) *
              (sampling sc t s u.val * sampling sc t s z'.val) := by
        refine Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [hcomm_sum]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_
        (fun _ _ _ => mul_nonneg (hZ_nn _) (mul_nonneg (hp_nn _) (hp_nn _)))
      intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hwCR, hwv, hwu, hwz, hwz', hvuw, hzzw⟩
      have hwvu : det v w u.val = 0 :=
        (det_collinear_trans huv.symm hwv.symm (det_self_left v u.val) hvuw).mpr
          (det_self_right v u.val)
      have hwzz : det z w z'.val = 0 :=
        (det_collinear_trans hz'z.symm hwz.symm (det_self_left z z'.val) hzzw).mpr
          (det_self_right z z'.val)
      have hstep_vw : stepSize v w = stepSize v u.val :=
        stepSize_eq_of_det_zero hwv.symm huv.symm hwvu
      have hwW : w ∈ Wset := Finset.mem_filter.mpr ⟨hwCR, hwv, hstep_vw ▸ huStep⟩
      exact Finset.mem_filter.mpr ⟨hwW, hwz, huC, huv, hwu.symm, hz'C, hz'z, hwz'.symm,
        hz'Step, hwvu, hwzz⟩
    · rw [mul_zero]
      exact Finset.sum_nonneg fun w _ => by
        split_ifs
        · exact mul_nonneg (hZ_nn _) (mul_nonneg (hp_nn _) (hp_nn _))
        · exact le_rfl
  calc
    (∑ u : sc.grid, ∑ z' : sc.grid,
        roundProbs sc t s u * roundProbs sc t s z' * event6Matrix sc t s aStar v z R_s u z')
        ≤ ∑ u : sc.grid, ∑ z' : sc.grid, ∑ w ∈ Wset,
            if w ≠ z ∧ u.val ∈ candidates sc t s ∧ u.val ≠ v ∧ u.val ≠ w ∧
                z'.val ∈ candidates sc t s ∧ z'.val ≠ z ∧ z'.val ≠ w ∧
                aStar < stepSize z z'.val ∧ det v w u.val = 0 ∧ det z w z'.val = 0 then
              (1 / ((sc.side : ℝ) * compensator sc t s w)) *
                (sampling sc t s u.val * sampling sc t s z'.val)
            else 0 := Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun z' _ => hterm u z'
    _ = ∑ u : sc.grid, ∑ w ∈ Wset, ∑ z' : sc.grid,
            if w ≠ z ∧ u.val ∈ candidates sc t s ∧ u.val ≠ v ∧ u.val ≠ w ∧
                z'.val ∈ candidates sc t s ∧ z'.val ≠ z ∧ z'.val ≠ w ∧
                aStar < stepSize z z'.val ∧ det v w u.val = 0 ∧ det z w z'.val = 0 then
              (1 / ((sc.side : ℝ) * compensator sc t s w)) *
                (sampling sc t s u.val * sampling sc t s z'.val)
            else 0 := by
        exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = ∑ w ∈ Wset, ∑ u : sc.grid, ∑ z' : sc.grid,
            if w ≠ z ∧ u.val ∈ candidates sc t s ∧ u.val ≠ v ∧ u.val ≠ w ∧
                z'.val ∈ candidates sc t s ∧ z'.val ≠ z ∧ z'.val ≠ w ∧
                aStar < stepSize z z'.val ∧ det v w u.val = 0 ∧ det z w z'.val = 0 then
              (1 / ((sc.side : ℝ) * compensator sc t s w)) *
                (sampling sc t s u.val * sampling sc t s z'.val)
            else 0 := Finset.sum_comm
    _ ≤ ∑ w ∈ Wset,
          (1 / ((sc.side : ℝ) * compensator sc t s w)) *
            ((∑ u ∈ (candidates sc t s).filter (fun u => u ≠ v ∧ u ≠ w ∧ det v w u = 0),
                sampling sc t s u) * C_z) := by
        apply Finset.sum_le_sum
        intro w hw
        have hwCR : w ∈ candR := (Finset.mem_filter.mp hw).1
        let Lvw := (candidates sc t s).filter (fun u => u ≠ v ∧ u ≠ w ∧ det v w u = 0)
        have hsum_nonneg : 0 ≤ (1 / ((sc.side : ℝ) * compensator sc t s w)) *
            ((∑ u ∈ Lvw, sampling sc t s u) * C_z) :=
          mul_nonneg (hZ_nn w) (mul_nonneg (Finset.sum_nonneg fun u _ => hp_nn u) hCz_nn)
        by_cases hwz : w = z
        · have hzero : (∑ u : sc.grid, ∑ z' : sc.grid,
              if w ≠ z ∧ u.val ∈ candidates sc t s ∧ u.val ≠ v ∧ u.val ≠ w ∧
                  z'.val ∈ candidates sc t s ∧ z'.val ≠ z ∧ z'.val ≠ w ∧
                  aStar < stepSize z z'.val ∧ det v w u.val = 0 ∧ det z w z'.val = 0 then
                (1 / ((sc.side : ℝ) * compensator sc t s w)) *
                  (sampling sc t s u.val * sampling sc t s z'.val)
              else 0) = 0 := by
            simp [hwz]
          rw [hzero]
          exact hsum_nonneg
        · by_cases hstep : aStar < stepSize z w
          · let Lzw := (candidates sc t s).filter (fun z' => z' ≠ z ∧ z' ≠ w ∧ det z w z' = 0)
            have hz_le : (∑ z' : sc.grid,
                if z'.val ∈ Lzw then sampling sc t s z'.val else 0) ≤ C_z := by
              calc
                (∑ z' : sc.grid, if z'.val ∈ Lzw then sampling sc t s z'.val else 0)
                    = ∑ z' ∈ sc.grid, if z' ∈ Lzw then sampling sc t s z' else 0 := by
                        rw [Finset.univ_eq_attach, Finset.sum_attach sc.grid
                          (fun z' => if z' ∈ Lzw then sampling sc t s z' else 0)]
                _ = ∑ z' ∈ Lzw, sampling sc t s z' := by
                        rw [← sum_filter_ite_eq_sum sc.grid (· ∈ Lzw)]
                        congr 1
                        ext z'
                        simp only [Finset.mem_filter]
                        exact ⟨And.right, fun hz' =>
                          ⟨((mem_candidates_iff sc t s z').mp (Finset.mem_filter.mp hz').1).1, hz'⟩⟩
                _ ≤ C_z := hG2_z w hwCR hwz hstep
            have hu_eq : (∑ u : sc.grid, if u.val ∈ Lvw then sampling sc t s u.val else 0) =
                ∑ u ∈ Lvw, sampling sc t s u := by
              calc
                (∑ u : sc.grid, if u.val ∈ Lvw then sampling sc t s u.val else 0)
                    = ∑ u ∈ sc.grid, if u ∈ Lvw then sampling sc t s u else 0 := by
                        rw [Finset.univ_eq_attach, Finset.sum_attach sc.grid
                          (fun u => if u ∈ Lvw then sampling sc t s u else 0)]
                _ = ∑ u ∈ Lvw, sampling sc t s u := by
                        rw [← sum_filter_ite_eq_sum sc.grid (· ∈ Lvw)]
                        congr 1
                        ext u
                        simp only [Finset.mem_filter]
                        exact ⟨And.right, fun hu' =>
                          ⟨((mem_candidates_iff sc t s u).mp (Finset.mem_filter.mp hu').1).1, hu'⟩⟩
            calc
              (∑ u : sc.grid, ∑ z' : sc.grid,
                  if w ≠ z ∧ u.val ∈ candidates sc t s ∧ u.val ≠ v ∧ u.val ≠ w ∧
                      z'.val ∈ candidates sc t s ∧ z'.val ≠ z ∧ z'.val ≠ w ∧
                      aStar < stepSize z z'.val ∧ det v w u.val = 0 ∧ det z w z'.val = 0 then
                    (1 / ((sc.side : ℝ) * compensator sc t s w)) *
                      (sampling sc t s u.val * sampling sc t s z'.val)
                  else 0)
                  ≤ ∑ u : sc.grid, ∑ z' : sc.grid,
                      if u.val ∈ Lvw ∧ z'.val ∈ Lzw then
                        (1 / ((sc.side : ℝ) * compensator sc t s w)) *
                          (sampling sc t s u.val * sampling sc t s z'.val)
                      else 0 := by
                    apply Finset.sum_le_sum
                    intro u _
                    apply Finset.sum_le_sum
                    intro z' _
                    split_ifs with h1 h2 h2
                    · exact le_rfl
                    · exfalso
                      rcases h1 with ⟨_, huC, huv, huw, hz'C, hz'z, hz'w, _, hvwu, hzwz⟩
                      apply h2
                      exact ⟨Finset.mem_filter.mpr ⟨huC, huv, huw, hvwu⟩,
                        Finset.mem_filter.mpr ⟨hz'C, hz'z, hz'w, hzwz⟩⟩
                    · exact mul_nonneg (hZ_nn w) (mul_nonneg (hp_nn u.val) (hp_nn z'.val))
                    · exact le_rfl
              _ = (1 / ((sc.side : ℝ) * compensator sc t s w)) *
                    ((∑ u : sc.grid, if u.val ∈ Lvw then sampling sc t s u.val else 0) *
                     (∑ z' : sc.grid, if z'.val ∈ Lzw then sampling sc t s z'.val else 0)) := by
                    rw [Finset.sum_mul, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun u _ => ?_
                    rw [← mul_assoc, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun z' _ => ?_
                    by_cases huL : u.val ∈ Lvw <;> by_cases hzL : z'.val ∈ Lzw <;> simp [huL, hzL, mul_assoc]
              _ ≤ (1 / ((sc.side : ℝ) * compensator sc t s w)) * ((∑ u ∈ Lvw, sampling sc t s u) * C_z) := by
                    rw [hu_eq]
                    exact mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_left hz_le (Finset.sum_nonneg fun u _ => hp_nn u))
                      (hZ_nn w)
          · have hzero : ∀ u z' : sc.grid,
                (if w ≠ z ∧ u.val ∈ candidates sc t s ∧ u.val ≠ v ∧ u.val ≠ w ∧
                    z'.val ∈ candidates sc t s ∧ z'.val ≠ z ∧ z'.val ≠ w ∧
                    aStar < stepSize z z'.val ∧ det v w u.val = 0 ∧ det z w z'.val = 0 then
                  (1 / ((sc.side : ℝ) * compensator sc t s w)) *
                    (sampling sc t s u.val * sampling sc t s z'.val)
                else 0) = 0 := by
              intro u z'
              split_ifs with h1
              · exfalso
                have heq : stepSize z w = stepSize z z'.val :=
                  stepSize_eq_of_det_zero (Ne.symm hwz) h1.2.2.2.2.2.1.symm h1.2.2.2.2.2.2.2.2.2
                exact hstep (heq ▸ h1.2.2.2.2.2.2.2.1)
              · rfl
            simp only [hzero, Finset.sum_const_zero]
            exact hsum_nonneg
    _ = (∑ w ∈ Wset, (1 / ((sc.side : ℝ) * compensator sc t s w)) *
          ∑ u ∈ (candidates sc t s).filter (fun u => u ≠ v ∧ u ≠ w ∧ det v w u = 0),
            sampling sc t s u) * C_z := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun w _ => by ring
    _ ≤ Q_v * C_z := mul_le_mul_of_nonneg_right hQ hCz_nn

end Event6RowColTot

section GammaLinearAndQuadTails

theorem event2_tail_le (sc : Schedule) (t : ℕ) (s : State) (x : Point)
    (wMax μ₀ threshold : ℝ)
    (hinc : 0 ≤ sc.increment t) (hshort : ∀ v, 0 ≤ sc.shortSurvival t v)
    (hlong : ∀ v, 0 ≤ s.longSurvival v)
    (hmax : ∀ w' : sc.grid, event2Weight sc t s x w' ≤ wMax)
    (hw : 0 < wMax) (hμ₀ : 0 < μ₀) (hμ_lt : μ₀ ≤ threshold)
    (hmean : ∑ w' : sc.grid, roundProbs sc t s w' * event2Weight sc t s x w' ≤ μ₀) :
    (∑ bits : sc.grid → Bool, roundLaw sc t s bits *
      (if threshold ≤ score (event2Weight sc t s x) bits then (1 : ℝ) else 0)) ≤
      (Real.exp 1 * μ₀ / threshold) ^ (threshold / wMax) :=
  roundLaw_weighted_chernoff sc t s (event2Weight sc t s x) wMax μ₀ threshold
    hinc hshort hlong (event2Weight_nonneg sc t s x hinc hshort hlong) hmax hw hμ₀ hμ_lt hmean

theorem event3_tail_le (sc : Schedule) (t : ℕ) (s : State) (v : Point) (R_s : Finset Point)
    (wMax μ₀ threshold : ℝ)
    (hinc : 0 ≤ sc.increment t) (hshort : ∀ w, 0 ≤ sc.shortSurvival t w)
    (hlong : ∀ w, 0 ≤ s.longSurvival w)
    (hmax : ∀ z' : sc.grid, event3Weight sc t s v R_s z' ≤ wMax)
    (hw : 0 < wMax) (hμ₀ : 0 < μ₀) (hμ_lt : μ₀ ≤ threshold)
    (hmean : ∑ z' : sc.grid, roundProbs sc t s z' * event3Weight sc t s v R_s z' ≤ μ₀) :
    (∑ bits : sc.grid → Bool, roundLaw sc t s bits *
      (if threshold ≤ score (event3Weight sc t s v R_s) bits then (1 : ℝ) else 0)) ≤
      (Real.exp 1 * μ₀ / threshold) ^ (threshold / wMax) :=
  roundLaw_weighted_chernoff sc t s (event3Weight sc t s v R_s) wMax μ₀ threshold
    hinc hshort hlong (event3Weight_nonneg sc t s v R_s hshort hlong) hmax hw hμ₀ hμ_lt hmean

theorem event4_tail_le (sc : Schedule) (t : ℕ) (s : State) (aStar : ℕ)
    (v : Point) (R_s : Finset Point) (z : Point) (wMax μ₀ threshold : ℝ)
    (hinc : 0 ≤ sc.increment t) (hshort : ∀ w, 0 ≤ sc.shortSurvival t w)
    (hlong : ∀ w, 0 ≤ s.longSurvival w)
    (hmax : ∀ z' : sc.grid, event4Weight sc t s aStar v R_s z z' ≤ wMax)
    (hw : 0 < wMax) (hμ₀ : 0 < μ₀) (hμ_lt : μ₀ ≤ threshold)
    (hmean : ∑ z' : sc.grid, roundProbs sc t s z' * event4Weight sc t s aStar v R_s z z' ≤ μ₀) :
    (∑ bits : sc.grid → Bool, roundLaw sc t s bits *
      (if threshold ≤ score (event4Weight sc t s aStar v R_s z) bits then (1 : ℝ) else 0)) ≤
      (Real.exp 1 * μ₀ / threshold) ^ (threshold / wMax) :=
  roundLaw_weighted_chernoff sc t s (event4Weight sc t s aStar v R_s z) wMax μ₀ threshold
    hinc hshort hlong (event4Weight_nonneg sc t s aStar v R_s z hshort hlong) hmax hw hμ₀ hμ_lt hmean

theorem event5a_tail_le (sc : Schedule) (t : ℕ) (s : State) (aStar : ℕ)
    (v z : Point) (R_s : Finset Point) (wMax μ₀ threshold : ℝ)
    (hinc : 0 ≤ sc.increment t) (hshort : ∀ w, 0 ≤ sc.shortSurvival t w)
    (hlong : ∀ w, 0 ≤ s.longSurvival w)
    (hmax : ∀ u : sc.grid, event5aWeight sc t s aStar v z R_s u ≤ wMax)
    (hw : 0 < wMax) (hμ₀ : 0 < μ₀) (hμ_lt : μ₀ ≤ threshold)
    (hmean : ∑ u : sc.grid, roundProbs sc t s u * event5aWeight sc t s aStar v z R_s u ≤ μ₀) :
    (∑ bits : sc.grid → Bool, roundLaw sc t s bits *
      (if threshold ≤ score (event5aWeight sc t s aStar v z R_s) bits then (1 : ℝ) else 0)) ≤
      (Real.exp 1 * μ₀ / threshold) ^ (threshold / wMax) :=
  roundLaw_weighted_chernoff sc t s (event5aWeight sc t s aStar v z R_s) wMax μ₀ threshold
    hinc hshort hlong (event5aWeight_nonneg sc t s aStar v z R_s hshort hlong) hmax hw hμ₀ hμ_lt hmean

theorem event5b_tail_le (sc : Schedule) (t : ℕ) (s : State) (aStar : ℕ)
    (z : Point) (μ₀ threshold : ℝ)
    (hinc : 0 ≤ sc.increment t) (hshort : ∀ w, 0 ≤ sc.shortSurvival t w)
    (hlong : ∀ w, 0 ≤ s.longSurvival w)
    (hμ₀ : 0 < μ₀) (hμ_lt : μ₀ ≤ threshold)
    (hmean : ∑ z' : sc.grid, roundProbs sc t s z' * event5bWeight sc t s aStar z z' ≤ μ₀) :
    (∑ bits : sc.grid → Bool, roundLaw sc t s bits *
      (if threshold ≤ score (event5bWeight sc t s aStar z) bits then (1 : ℝ) else 0)) ≤
      (Real.exp 1 * μ₀ / threshold) ^ threshold := by
  have hle : ∀ z' : sc.grid, event5bWeight sc t s aStar z z' ≤ 1 := by
    intro z'
    unfold event5bWeight
    split_ifs <;> norm_num
  simpa using roundLaw_weighted_chernoff sc t s (event5bWeight sc t s aStar z) 1 μ₀ threshold
    hinc hshort hlong (event5bWeight_nonneg sc t s aStar z) hle zero_lt_one hμ₀ hμ_lt hmean

theorem event6_quad_tail_le (sc : Schedule) (t : ℕ) (s : State) (aStar : ℕ)
    (v z : Point) (R_s : Finset Point) (E0 E1 E2 threshold : ℝ) (m : ℕ)
    {C_v C_z Q_v : ℝ}
    (hinc : 0 ≤ sc.increment t) (hshort : ∀ w, 0 ≤ sc.shortSurvival t w)
    (hlong : ∀ w, 0 ≤ s.longSurvival w)
    (hE2_nn : 0 ≤ E2) (hCv_nn : 0 ≤ C_v) (hCz_nn : 0 ≤ C_z)
    (hinv : ∀ w ∈ openInRectangle sc s R_s, 1 / ((sc.side : ℝ) * compensator sc t s w) ≤ E2)
    (hG2_u : ∀ u0 ∈ candidates sc t s, u0 ≠ v → aStar < stepSize v u0 →
      (∑ w ∈ (openInRectangle sc s R_s).filter (fun w => w ≠ v ∧ w ≠ u0 ∧ det v u0 w = 0),
        1 / ((sc.side : ℝ) * compensator sc t s w)) ≤ C_v)
    (hG2_z' : ∀ z0 ∈ candidates sc t s, z0 ≠ z → aStar < stepSize z z0 →
      (∑ w ∈ (openInRectangle sc s R_s).filter (fun w => w ≠ z ∧ w ≠ z0 ∧ det z z0 w = 0),
        1 / ((sc.side : ℝ) * compensator sc t s w)) ≤ C_z)
    (hG2_z : ∀ w ∈ openInRectangle sc s R_s, w ≠ z → aStar < stepSize z w →
      (∑ z' ∈ (candidates sc t s).filter (fun z' => z' ≠ z ∧ z' ≠ w ∧ det z w z' = 0),
        sampling sc t s z') ≤ C_z)
    (hG2_v : ∀ w ∈ openInRectangle sc s R_s, w ≠ v → aStar < stepSize v w →
      (∑ u ∈ (candidates sc t s).filter (fun u => u ≠ v ∧ u ≠ w ∧ det v w u = 0),
        sampling sc t s u) ≤ C_v)
    (hprodE1 : C_v * C_z ≤ E1)
    (hQ : (∑ w ∈ (openInRectangle sc s R_s).filter (fun w => w ≠ v ∧ aStar < stepSize v w),
        (1 / ((sc.side : ℝ) * compensator sc t s w)) *
          ∑ u ∈ (candidates sc t s).filter (fun u => u ≠ v ∧ u ≠ w ∧ det v w u = 0),
            sampling sc t s u) ≤ Q_v)
    (hprodE0 : Q_v * C_z ≤ E0)
    (hthresh : 0 < threshold) :
    (∑ bits : sc.grid → Bool, roundLaw sc t s bits *
      (if threshold ≤ quadScore (event6Matrix sc t s aStar v z R_s) bits then (1 : ℝ) else 0)) ≤
      (((2 * (m : ℝ)) ^ 2 * max E0 (max E1 E2)) / threshold) ^ m := by
  refine roundLaw_quad_score_tail sc t s (event6Matrix sc t s aStar v z R_s) E0 E1 E2 threshold m
    hinc hshort hlong
    (event6Matrix_nonneg sc t s aStar v z R_s hshort hlong)
    (event6Matrix_diag sc t s aStar v z R_s)
    (event6Matrix_le sc t s aStar v z R_s E2 hE2_nn hinv)
    (fun u => (event6Matrix_row_sum_le sc t s aStar v z R_s hinc hshort hlong hCv_nn hCz_nn
      hG2_u hG2_z u).trans hprodE1)
    (fun z' => (event6Matrix_col_sum_le sc t s aStar v z R_s hinc hshort hlong hCz_nn hCv_nn
      hG2_z' hG2_v z').trans (by linarith [mul_comm C_z C_v]))
    ((event6Matrix_tot_sum_le sc t s aStar v z R_s hinc hshort hlong hCz_nn hG2_z hQ).trans hprodE0)
    hthresh

end GammaLinearAndQuadTails

section UnifiedGammaSystem

structure LinSpec (ι : Type*) where
  coeff : ι → ℝ
  wMax : ℝ
  thresh : ℝ
  coeff_nonneg : ∀ i, 0 ≤ coeff i
  coeff_le : ∀ i, coeff i ≤ wMax
  wMax_nonneg : 0 ≤ wMax

structure QuadSpec (ι : Type*) where
  mat : ι → ι → ℝ
  entryMax : ℝ
  rowThresh : ℝ
  thresh : ℝ
  mat_nonneg : ∀ u v, 0 ≤ mat u v
  mat_diag : ∀ u, mat u u = 0
  mat_le : ∀ u v, mat u v ≤ entryMax
  entryMax_nonneg : 0 ≤ entryMax
  rowThresh_nonneg : 0 ≤ rowThresh

/-- Pack arbitrary lists of linear and quadratic tests into a single `GoodSystem`. -/
def toGoodSystem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (linTests : List (LinSpec ι)) (quadTests : List (QuadSpec ι)) : GoodSystem ι where
  numLin := linTests.length
  linCoeff k := (linTests.get k).coeff
  linMax k := (linTests.get k).wMax
  linThresh k := (linTests.get k).thresh
  linCoeff_nonneg k := (linTests.get k).coeff_nonneg
  linCoeff_le k := (linTests.get k).coeff_le
  linMax_nonneg k := (linTests.get k).wMax_nonneg
  numQuad := quadTests.length
  quadMat q := (quadTests.get q).mat
  quadEntryMax q := (quadTests.get q).entryMax
  quadRowThresh q := (quadTests.get q).rowThresh
  quadThresh q := (quadTests.get q).thresh
  quadMat_nonneg q := (quadTests.get q).mat_nonneg
  quadMat_diag q := (quadTests.get q).mat_diag
  quadMat_le q := (quadTests.get q).mat_le
  quadEntryMax_nonneg q := (quadTests.get q).entryMax_nonneg
  quadRowThresh_nonneg q := (quadTests.get q).rowThresh_nonneg

/-- `FullGood` is down-closed with respect to `TypicalLipschitzExtension.support` subset order. -/
theorem fullGood_downClosed_support {ι : Type*} [Fintype ι] [DecidableEq ι]
    (sys : GoodSystem ι) {x y : ι → Bool}
    (hxy : TypicalLipschitzExtension.support x ⊆ TypicalLipschitzExtension.support y)
    (hy : FullGood sys y) : FullGood sys x := by
  refine fullGood_downClosed sys ?_ hy
  intro i
  cases hx : x i
  · exact Bool.false_le _
  · have hi : i ∈ TypicalLipschitzExtension.support x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
    have hyi := Finset.mem_filter.mp (hxy hi)
    simp [hyi.2]

theorem tightenedGood_flipTrue_fullGood {ι : Type*} [Fintype ι] [DecidableEq ι]
    (sys : GoodSystem ι) {x : ι → Bool} (hx : TightenedGood sys x) (i : ι) :
    FullGood sys (flipTrue x i) :=
  flipTrue_mem_fullGood sys hx i

/-- Unified failure probability bound on `TightenedGood (toGoodSystem ...)` under `roundLaw`. -/
theorem roundLaw_gammaSystem_budget_le (sc : Schedule) (t : ℕ) (s : State)
    (linTests : List (LinSpec sc.grid)) (quadTests : List (QuadSpec sc.grid))
    (hinc : 0 ≤ sc.increment t) (hshort : ∀ v, 0 ≤ sc.shortSurvival t v)
    (hlong : ∀ v, 0 ≤ s.longSurvival v)
    (εLin εRow εCol εQuad : ℝ)
    (hlin : ∀ k : Fin linTests.length,
      (∑ bits : sc.grid → Bool, roundLaw sc t s bits *
        (if (linTests.get k).thresh - (linTests.get k).wMax ≤
            score (linTests.get k).coeff bits then (1 : ℝ) else 0)) ≤ εLin)
    (hrow : ∀ q : Fin quadTests.length, ∀ u : sc.grid,
      (∑ bits : sc.grid → Bool, roundLaw sc t s bits *
        (if (quadTests.get q).rowThresh - (quadTests.get q).entryMax ≤
            score ((quadTests.get q).mat u) bits then (1 : ℝ) else 0)) ≤ εRow)
    (hcol : ∀ q : Fin quadTests.length, ∀ v : sc.grid,
      (∑ bits : sc.grid → Bool, roundLaw sc t s bits *
        (if (quadTests.get q).rowThresh - (quadTests.get q).entryMax ≤
            score (fun u => (quadTests.get q).mat u v) bits then (1 : ℝ) else 0)) ≤ εCol)
    (hquad : ∀ q : Fin quadTests.length,
      (∑ bits : sc.grid → Bool, roundLaw sc t s bits *
        (if (quadTests.get q).thresh - 2 * (quadTests.get q).rowThresh ≤
            quadScore (quadTests.get q).mat bits then (1 : ℝ) else 0)) ≤ εQuad) :
    (∑ bits : sc.grid → Bool, roundLaw sc t s bits *
      (if TightenedGood (toGoodSystem linTests quadTests) bits then (0 : ℝ) else 1)) ≤
      (linTests.length : ℝ) * εLin +
        (quadTests.length : ℝ) *
          ((sc.grid.card : ℝ) * εRow + (sc.grid.card : ℝ) * εCol + εQuad) := by
  have hprob := not_tightenedGood_prob_le (toGoodSystem linTests quadTests) (roundProbs sc t s)
    (roundProbs_nonneg sc t s hinc hshort hlong) (roundProbs_le_one sc t s)
    (fun _ => εLin) (fun _ _ => εRow) (fun _ _ => εCol) (fun _ => εQuad)
    (fun k => by
      have hk := hlin k
      simp_rw [roundLaw_eq_law] at hk
      refine le_trans (le_of_eq ?_) hk
      refine Finset.sum_congr rfl fun x _ => ?_
      change roundLaw sc t s x *
            (if (linTests.get k).thresh - (linTests.get k).wMax ≤
                score (linTests.get k).coeff x then (1 : ℝ) else 0) =
          roundLaw sc t s x *
            (if (linTests.get k).thresh - (linTests.get k).wMax ≤
                score (linTests.get k).coeff x then (1 : ℝ) else 0)
      congr! 1)
    (fun q u => by
      have hqu := hrow q u
      simp_rw [roundLaw_eq_law] at hqu
      refine le_trans (le_of_eq ?_) hqu
      refine Finset.sum_congr rfl fun x _ => ?_
      change roundLaw sc t s x *
            (if (quadTests.get q).rowThresh - (quadTests.get q).entryMax ≤
                score ((quadTests.get q).mat u) x then (1 : ℝ) else 0) =
          roundLaw sc t s x *
            (if (quadTests.get q).rowThresh - (quadTests.get q).entryMax ≤
                score ((quadTests.get q).mat u) x then (1 : ℝ) else 0)
      congr! 1)
    (fun q v => by
      have hqv := hcol q v
      simp_rw [roundLaw_eq_law] at hqv
      refine le_trans (le_of_eq ?_) hqv
      refine Finset.sum_congr rfl fun x _ => ?_
      change roundLaw sc t s x *
            (if (quadTests.get q).rowThresh - (quadTests.get q).entryMax ≤
                score (fun u => (quadTests.get q).mat u v) x then (1 : ℝ) else 0) =
          roundLaw sc t s x *
            (if (quadTests.get q).rowThresh - (quadTests.get q).entryMax ≤
                score (fun u => (quadTests.get q).mat u v) x then (1 : ℝ) else 0)
      congr! 1)
    (fun q => by
      have hqq := hquad q
      simp_rw [roundLaw_eq_law] at hqq
      refine le_trans (le_of_eq ?_) hqq
      refine Finset.sum_congr rfl fun x _ => ?_
      change roundLaw sc t s x *
            (if (quadTests.get q).thresh - 2 * (quadTests.get q).rowThresh ≤
                quadScore (quadTests.get q).mat x then (1 : ℝ) else 0) =
          roundLaw sc t s x *
            (if (quadTests.get q).thresh - 2 * (quadTests.get q).rowThresh ≤
                quadScore (quadTests.get q).mat x then (1 : ℝ) else 0)
      congr! 1)
  simp_rw [← roundLaw_eq_law] at hprob
  have hlin_sum : (∑ _k : Fin (toGoodSystem linTests quadTests).numLin, εLin) =
      (linTests.length : ℝ) * εLin := by
    change (∑ _k : Fin linTests.length, εLin) = _
    simp
  have hrow_sum : (∑ _q : Fin (toGoodSystem linTests quadTests).numQuad, ∑ _i : sc.grid, εRow) =
      (quadTests.length : ℝ) * ((sc.grid.card : ℝ) * εRow) := by
    change (∑ _q : Fin quadTests.length, ∑ _i : sc.grid, εRow) = _
    simp
  have hcol_sum : (∑ _q : Fin (toGoodSystem linTests quadTests).numQuad, ∑ _j : sc.grid, εCol) =
      (quadTests.length : ℝ) * ((sc.grid.card : ℝ) * εCol) := by
    change (∑ _q : Fin quadTests.length, ∑ _j : sc.grid, εCol) = _
    simp
  have hquad_sum : (∑ _q : Fin (toGoodSystem linTests quadTests).numQuad, εQuad) =
      (quadTests.length : ℝ) * εQuad := by
    change (∑ _q : Fin quadTests.length, εQuad) = _
    simp
  linarith [hprob, hlin_sum, hrow_sum, hcol_sum, hquad_sum]

end UnifiedGammaSystem

end NibbleGammaSystem

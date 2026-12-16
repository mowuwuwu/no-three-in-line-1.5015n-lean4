import WeightedBernoulliChernoff
import NibbleOverlapFactors
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity

/-! Lemma 4.3a probabilistic primitives:
1. Multiplicative weighted-Bernoulli Chernoff tail (`weighted_chernoff_tail`),
2. Higher-moment & tail closure for strictly off-diagonal quadratic Bernoulli forms
   `F_nc` (`quadratic_bernoulli_moment`, `quad_score_tail`),
3. Down-closed 1-tightened good event `TightenedGood` -> `FullGood` flip preservation
   and union-bound tail estimate (`flip_mem_fullGood`, `not_tightenedGood_prob_le`). -/

open PrefixBernoulli WeightedBernoulliChernoff NibbleOverlapFactors
open scoped BigOperators

namespace GammaMinusOneTail

section WeightedChernoff

theorem exp_mul_sub_one_le {a t : ℝ} (ha : 0 ≤ a) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp (t * a) - 1 ≤ t * (Real.exp a - 1) := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp
  rcases eq_or_lt_of_le ht1 with rfl | ht_lt
  · simp
  let g : ℝ → ℝ := fun s => Real.exp (s * a) - 1 - s * (Real.exp a - 1)
  let g' : ℝ → ℝ := fun s => a * Real.exp (s * a) - (Real.exp a - 1)
  have hderiv : ∀ s : ℝ, HasDerivAt g (g' s) s := by
    intro s
    have hmul : HasDerivAt (fun x : ℝ => x * a) a s := by
      simpa using (hasDerivAt_id s).mul_const a
    have hexp : HasDerivAt (fun x : ℝ => Real.exp (x * a)) (Real.exp (s * a) * a) s :=
      hmul.exp
    have hlin : HasDerivAt (fun x : ℝ => x * (Real.exp a - 1)) (Real.exp a - 1) s := by
      simpa using (hasDerivAt_id s).mul_const (Real.exp a - 1)
    convert (hexp.sub_const 1).sub hlin using 1
    dsimp [g']
    ring
  have hcont : Continuous g :=
    continuous_iff_continuousAt.mpr fun s => (hderiv s).continuousAt
  obtain ⟨c1, hc1, hslope1⟩ := exists_hasDerivAt_eq_slope g g' ht_pos
    hcont.continuousOn (fun s _ => hderiv s)
  obtain ⟨c2, hc2, hslope2⟩ := exists_hasDerivAt_eq_slope g g' ht_lt
    hcont.continuousOn (fun s _ => hderiv s)
  have hc12 : c1 ≤ c2 := hc1.2.le.trans hc2.1.le
  have hg'_mono : g' c1 ≤ g' c2 := by
    dsimp [g']
    have hexp_le : Real.exp (c1 * a) ≤ Real.exp (c2 * a) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc12 ha)
    linarith [mul_le_mul_of_nonneg_left hexp_le ha]
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : g 1 = 0 := by simp [g]
  have h1 : g t / t = g' c1 := by
    simpa [hg0] using hslope1.symm
  have h2 : (-g t) / (1 - t) = g' c2 := by
    simpa [hg1] using hslope2.symm
  have hfrac : g t / t ≤ (-g t) / (1 - t) := by rw [h1, h2]; exact hg'_mono
  have h1mt : 0 < 1 - t := sub_pos.mpr ht_lt
  have hcleared : g t * (1 - t) ≤ (-g t) * t := by
    have hmul1 := mul_le_mul_of_nonneg_right hfrac (mul_pos ht_pos h1mt).le
    have : g t / t * (t * (1 - t)) = g t * (1 - t) := by field_simp [ht_pos.ne']
    have : (-g t) / (1 - t) * (t * (1 - t)) = (-g t) * t := by field_simp [h1mt.ne']
    linarith
  have hgt_nonpos : g t ≤ 0 := by linarith
  dsimp [g] at hgt_nonpos
  linarith

theorem weighted_chernoff_tail {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p c : ι → ℝ) (wMax μ₀ threshold : ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (hc0 : ∀ i, 0 ≤ c i) (hc_le : ∀ i, c i ≤ wMax)
    (hw : 0 < wMax) (hμ₀ : 0 < μ₀) (hμ_lt : μ₀ ≤ threshold)
    (hmean : ∑ i, p i * c i ≤ μ₀) :
    (∑ x : ι → Bool, law p x * (if threshold ≤ score c x then (1 : ℝ) else 0)) ≤
      (Real.exp 1 * μ₀ / threshold) ^ (threshold / wMax) := by
  have hthresh : 0 < threshold := hμ₀.trans_le hμ_lt
  let r : ℝ := threshold / μ₀
  have hr_ge : 1 ≤ r := by
    dsimp [r]
    exact (one_le_div hμ₀).mpr hμ_lt
  have hr_pos : 0 < r := zero_lt_one.trans_le hr_ge
  let θ : ℝ := Real.log r / wMax
  have hθ_nn : 0 ≤ θ := div_nonneg (Real.log_nonneg hr_ge) hw.le
  have htail := WeightedBernoulliChernoff.upper_tail p c θ threshold hθ_nn hp0 hp1
  have hmgf_sum : ∑ i, p i * (Real.exp (θ * c i) - 1) ≤ threshold / wMax := by
    have hterm : ∀ i, p i * (Real.exp (θ * c i) - 1) ≤ (threshold / (μ₀ * wMax)) * (p i * c i) := by
      intro i
      have ht0 : 0 ≤ c i / wMax := div_nonneg (hc0 i) hw.le
      have ht1 : c i / wMax ≤ 1 := (div_le_one hw).mpr (hc_le i)
      have hexp : Real.exp (θ * c i) - 1 ≤ (c i / wMax) * (Real.exp (Real.log r) - 1) := by
        rw [show θ * c i = (c i / wMax) * Real.log r by dsimp [θ]; ring]
        exact exp_mul_sub_one_le (Real.log_nonneg hr_ge) ht0 ht1
      rw [Real.exp_log hr_pos] at hexp
      have hexp2 : Real.exp (θ * c i) - 1 ≤ (r / wMax) * c i := by
        calc
          _ ≤ (c i / wMax) * (r - 1) := hexp
          _ ≤ (c i / wMax) * r := mul_le_mul_of_nonneg_left (by linarith) ht0
          _ = (r / wMax) * c i := by ring
      calc
        p i * (Real.exp (θ * c i) - 1)
            ≤ p i * ((r / wMax) * c i) := mul_le_mul_of_nonneg_left hexp2 (hp0 i)
        _ = (threshold / (μ₀ * wMax)) * (p i * c i) := by
          dsimp [r]
          ring
    calc
      ∑ i, p i * (Real.exp (θ * c i) - 1)
          ≤ ∑ i, (threshold / (μ₀ * wMax)) * (p i * c i) :=
        Finset.sum_le_sum fun i _ => hterm i
      _ = (threshold / (μ₀ * wMax)) * ∑ i, p i * c i := by rw [← Finset.mul_sum]
      _ ≤ (threshold / (μ₀ * wMax)) * μ₀ :=
        mul_le_mul_of_nonneg_left hmean (div_nonneg hthresh.le (mul_nonneg hμ₀.le hw.le))
      _ = threshold / wMax := by field_simp [hμ₀.ne']
  have hexp_eq :
      -θ * threshold + (threshold / wMax) =
        (threshold / wMax) * Real.log (Real.exp 1 * μ₀ / threshold) := by
    have hpos1 : (0 : ℝ) < Real.exp 1 * μ₀ / threshold := by positivity
    have hlog_eq : Real.log (Real.exp 1 * μ₀ / threshold) = 1 - Real.log r := by
      rw [Real.log_div (mul_pos (Real.exp_pos 1) hμ₀).ne' hthresh.ne',
        Real.log_mul (Real.exp_pos 1).ne' hμ₀.ne', Real.log_exp]
      dsimp [r]
      rw [Real.log_div hthresh.ne' hμ₀.ne']
      ring
    rw [hlog_eq]
    dsimp [θ]
    ring
  have hrhs :
      Real.exp (-θ * threshold + ∑ i, p i * (Real.exp (θ * c i) - 1)) ≤
        (Real.exp 1 * μ₀ / threshold) ^ (threshold / wMax) := by
    have hle1 : -θ * threshold + ∑ i, p i * (Real.exp (θ * c i) - 1) ≤
        -θ * threshold + (threshold / wMax) := add_le_add le_rfl hmgf_sum
    refine (Real.exp_le_exp.mpr hle1).trans_eq ?_
    rw [hexp_eq, mul_comm, Real.rpow_def_of_pos (by positivity)]
  exact htail.trans hrhs

end WeightedChernoff

section QuadraticMoment

def quadScore {ι : Type*} [Fintype ι] (A : ι → ι → ℝ) (x : ι → Bool) : ℝ :=
  ∑ u, ∑ v, A u v * bit (x u) * bit (x v)

theorem quadScore_nonneg {ι : Type*} [Fintype ι] (A : ι → ι → ℝ)
    (hA : ∀ u v, 0 ≤ A u v) (x : ι → Bool) :
    0 ≤ quadScore A x := by
  unfold quadScore
  refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => ?_
  have hbu : 0 ≤ bit (x u) := by cases x u <;> simp [bit]
  have hbv : 0 ≤ bit (x v) := by cases x v <;> simp [bit]
  exact mul_nonneg (mul_nonneg (hA u v) hbu) hbv

theorem law_nonneg {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (x : ι → Bool) :
    0 ≤ law p x := by
  unfold law
  refine Finset.prod_nonneg fun i _ => ?_
  cases hx : x i
  · simpa [weight, hx] using sub_nonneg.mpr (hp1 i)
  · simpa [weight, hx] using hp0 i

theorem bit_sq (b : Bool) : bit b * bit b = bit b := by
  cases b <;> simp [bit]

theorem sum_law_prod_bit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (T : Finset ι) :
    (∑ x : ι → Bool, law p x * ∏ t ∈ T, bit (x t)) = ∏ t ∈ T, p t := by
  have hcyl : ∀ x : ι → Bool,
      law p x * ∏ t ∈ T, bit (x t) =
        if (∀ i ∈ T, x i = true) ∧ (∀ i ∈ (∅ : Finset ι), x i = false) then law p x else 0 := by
    intro x
    by_cases hT : ∀ i ∈ T, x i = true
    · have hprod : ∏ t ∈ T, bit (x t) = 1 :=
        Finset.prod_eq_one fun t ht => by simp [bit, hT t ht]
      split_ifs with hc
      · simp [hprod]
      · exfalso
        exact hc ⟨hT, fun _ hi => (Finset.notMem_empty _ hi).elim⟩
    · have hex : ∃ t ∈ T, x t = false := by
        by_contra! hall
        exact hT fun t ht => Bool.eq_true_of_not_eq_false (hall t ht)
      rcases hex with ⟨t, ht, hbf⟩
      have hprod : ∏ s ∈ T, bit (x s) = 0 :=
        Finset.prod_eq_zero ht (by simp [bit, hbf])
      split_ifs with hc
      · exfalso
        exact hT hc.1
      · simp [hprod]
  simp_rw [hcyl]
  rw [include_avoid_cylinder p T ∅ (Finset.disjoint_empty_right T)]
  simp

theorem prod_bit_insert {ι : Type*} [DecidableEq ι]
    (x : ι → Bool) (T : Finset ι) (u : ι) :
    (∏ t ∈ T, bit (x t)) * bit (x u) = ∏ t ∈ insert u T, bit (x t) := by
  by_cases hu : u ∈ T
  · rw [Finset.insert_eq_of_mem hu, ← Finset.mul_prod_erase T (fun t => bit (x t)) hu]
    calc
      (bit (x u) * ∏ t ∈ T.erase u, bit (x t)) * bit (x u)
          = (bit (x u) * bit (x u)) * ∏ t ∈ T.erase u, bit (x t) := by ring
      _ = bit (x u) * ∏ t ∈ T.erase u, bit (x t) := by rw [bit_sq]
  · rw [Finset.prod_insert hu, mul_comm]

theorem quadratic_bernoulli_moment {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (A : ι → ι → ℝ) (E0 E1 E2 : ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (_hp1 : ∀ i, p i ≤ 1)
    (hA0 : ∀ u v, 0 ≤ A u v) (hdiag : ∀ u, A u u = 0)
    (hE2 : ∀ u v, A u v ≤ E2)
    (hrow : ∀ u, ∑ v, p v * A u v ≤ E1)
    (hcol : ∀ v, ∑ u, p u * A u v ≤ E1)
    (htot : ∑ u, ∑ v, p u * p v * A u v ≤ E0) :
    ∀ (m : ℕ) (T : Finset ι),
      (∑ x : ι → Bool, law p x * ((∏ t ∈ T, bit (x t)) * (quadScore A x) ^ m)) ≤
        ((T.card + 2 * m : ℝ) ^ (2 * m)) * (∏ t ∈ T, p t) * (max E0 (max E1 E2)) ^ m := by
  let M : ℝ := max E0 (max E1 E2)
  have hE0_le : E0 ≤ M := le_max_left _ _
  have hE1_le : E1 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hE2_le : E2 ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hE0_nn : 0 ≤ E0 :=
    (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
      mul_nonneg (mul_nonneg (hp0 u) (hp0 v)) (hA0 u v)).trans htot
  have hM_nn : 0 ≤ M := hE0_nn.trans hE0_le
  intro m
  induction m with
  | zero =>
    intro T
    simp only [mul_zero, pow_zero, one_mul, mul_one]
    exact (sum_law_prod_bit p T).le
  | succ m ih =>
    intro T
    have hsplit_uv : ∀ x : ι → Bool,
        (∏ t ∈ T, bit (x t)) * (quadScore A x) ^ (m + 1) =
          ∑ u : ι, ∑ v : ι,
            A u v * ((∏ t ∈ insert u (insert v T), bit (x t)) * (quadScore A x) ^ m) := by
      intro x
      rw [pow_succ', ← mul_assoc, show (∏ t ∈ T, bit (x t)) * quadScore A x =
          ∑ u : ι, ∑ v : ι, A u v * (∏ t ∈ insert u (insert v T), bit (x t)) by
        unfold quadScore
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        calc
          (∏ t ∈ T, bit (x t)) * (A u v * bit (x u) * bit (x v))
              = A u v * (((∏ t ∈ T, bit (x t)) * bit (x v)) * bit (x u)) := by ring
          _ = A u v * ∏ t ∈ insert u (insert v T), bit (x t) := by
              rw [prod_bit_insert x T v, prod_bit_insert x (insert v T) u]]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => by ring
    have hexp_eq :
        (∑ x : ι → Bool, law p x * ((∏ t ∈ T, bit (x t)) * (quadScore A x) ^ (m + 1))) =
          ∑ u : ι, ∑ v : ι, A u v *
            (∑ x : ι → Bool, law p x *
              ((∏ t ∈ insert u (insert v T), bit (x t)) * (quadScore A x) ^ m)) := by
      calc
        ∑ x : ι → Bool, law p x * ((∏ t ∈ T, bit (x t)) * (quadScore A x) ^ (m + 1))
            = ∑ x : ι → Bool, ∑ u : ι, ∑ v : ι,
                A u v * (law p x * ((∏ t ∈ insert u (insert v T), bit (x t)) * (quadScore A x) ^ m)) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [hsplit_uv x, Finset.mul_sum]
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun v _ => by ring
        _ = ∑ u : ι, ∑ x : ι → Bool, ∑ v : ι,
              A u v * (law p x * ((∏ t ∈ insert u (insert v T), bit (x t)) * (quadScore A x) ^ m)) :=
            Finset.sum_comm
        _ = ∑ u : ι, ∑ v : ι, ∑ x : ι → Bool,
              A u v * (law p x * ((∏ t ∈ insert u (insert v T), bit (x t)) * (quadScore A x) ^ m)) :=
            Finset.sum_congr rfl fun u _ => Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
            rw [← Finset.mul_sum]
    rw [hexp_eq]
    have hterm_le : ∀ u v : ι,
        A u v * (∑ x : ι → Bool, law p x *
            ((∏ t ∈ insert u (insert v T), bit (x t)) * (quadScore A x) ^ m)) ≤
          A u v * (((((insert u (insert v T)).card : ℝ) + 2 * (m : ℝ)) ^ (2 * m)) *
            (∏ t ∈ insert u (insert v T), p t) * M ^ m) := by
      intro u v
      exact mul_le_mul_of_nonneg_left (ih (insert u (insert v T))) (hA0 u v)
    have hcard_ins2 : ∀ u v : ι,
        ((insert u (insert v T)).card : ℝ) + 2 * (m : ℝ) ≤
          (T.card : ℝ) + 2 * ((m + 1 : ℕ) : ℝ) := by
      intro u v
      have hc : (insert u (insert v T)).card ≤ T.card + 2 := by
        have h1 := Finset.card_insert_le u (insert v T)
        have h2 := Finset.card_insert_le v T
        omega
      have hcR : ((insert u (insert v T)).card : ℝ) ≤ (T.card : ℝ) + 2 := by
        exact_mod_cast hc
      push_cast
      linarith
    have hpow_le : ∀ u v : ι,
        (((insert u (insert v T)).card : ℝ) + 2 * (m : ℝ)) ^ (2 * m) ≤
          ((T.card : ℝ) + 2 * ((m + 1 : ℕ) : ℝ)) ^ (2 * m) := fun u v =>
      pow_le_pow_left₀ (by positivity) (hcard_ins2 u v) (2 * m)
    let K := ((T.card : ℝ) + 2 * ((m + 1 : ℕ) : ℝ)) ^ (2 * m) * (∏ t ∈ T, p t) * M ^ m
    have hP_nn : 0 ≤ ∏ t ∈ T, p t := Finset.prod_nonneg fun t _ => hp0 t
    have hK_nn : 0 ≤ K := by positivity
    have hbound1 :
        (∑ u : ι, ∑ v : ι, A u v *
            (∑ x : ι → Bool, law p x *
              ((∏ t ∈ insert u (insert v T), bit (x t)) * (quadScore A x) ^ m))) ≤
          K * ∑ u : ι, ∑ v : ι,
            A u v * (if u ∈ T then 1 else p u) * (if v ∈ T then 1 else p v) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ => ?_
      refine (hterm_le u v).trans ?_
      by_cases huv : u = v
      · subst huv
        simp [hdiag u]
      · have hprod_split :
            ∏ t ∈ insert u (insert v T), p t =
              (if u ∈ T then 1 else p u) * (if v ∈ T then 1 else p v) * ∏ t ∈ T, p t := by
          by_cases hu : u ∈ T <;> by_cases hv : v ∈ T
          · simp [hu, hv, Finset.insert_eq_of_mem]
          · have hu' : u ∈ insert v T := Finset.mem_insert_of_mem hu
            rw [Finset.insert_eq_of_mem hu', Finset.prod_insert hv]
            simp [hu, hv]
          · rw [Finset.prod_insert (by simp [hu, huv]), Finset.insert_eq_of_mem hv]
            simp [hu, hv]
          · rw [Finset.prod_insert (by simp [hu, huv]), Finset.prod_insert hv]
            simp [hu, hv, mul_assoc]
        rw [hprod_split]
        have h1 : A u v * (((((insert u (insert v T)).card : ℝ) + 2 * (m : ℝ)) ^ (2 * m)) *
              ((if u ∈ T then 1 else p u) * (if v ∈ T then 1 else p v) * ∏ t ∈ T, p t) * M ^ m) ≤
            A u v * (((((T.card : ℝ) + 2 * ((m + 1 : ℕ) : ℝ)) ^ (2 * m)) *
              ((if u ∈ T then 1 else p u) * (if v ∈ T then 1 else p v) * ∏ t ∈ T, p t) * M ^ m)) := by
          have hpu : 0 ≤ (if u ∈ T then (1 : ℝ) else p u) := by split_ifs <;> linarith [hp0 u]
          have hpv : 0 ≤ (if v ∈ T then (1 : ℝ) else p v) := by split_ifs <;> linarith [hp0 v]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hpow_le u v) (mul_nonneg (mul_nonneg hpu hpv) hP_nn))
              (pow_nonneg hM_nn m))
            (hA0 u v)
        exact h1.trans_eq (by dsimp [K]; ring)
    have hsum4 :
        (∑ u : ι, ∑ v : ι,
            A u v * (if u ∈ T then (1 : ℝ) else p u) * (if v ∈ T then (1 : ℝ) else p v)) ≤
          ((T.card : ℝ) + 1) ^ 2 * M := by
      have hterm_eq : ∀ u v : ι,
          A u v * (if u ∈ T then (1 : ℝ) else p u) * (if v ∈ T then (1 : ℝ) else p v) =
            (if u ∈ T ∧ v ∈ T then A u v else 0) +
            (if u ∈ T ∧ v ∉ T then p v * A u v else 0) +
            (if u ∉ T ∧ v ∈ T then p u * A u v else 0) +
            (if u ∉ T ∧ v ∉ T then p u * p v * A u v else 0) := by
        intro u v
        by_cases hu : u ∈ T <;> by_cases hv : v ∈ T <;> simp [hu, hv] <;> ring
      simp_rw [hterm_eq, Finset.sum_add_distrib]
      have hTT : (∑ u : ι, ∑ v : ι, if u ∈ T ∧ v ∈ T then A u v else 0) ≤
          (T.card : ℝ) ^ 2 * M := by
        have hfl_eq : (∑ u : ι, ∑ v : ι, if u ∈ T ∧ v ∈ T then A u v else 0) =
            ∑ u ∈ T, ∑ v ∈ T, A u v := by
          have h1 : ∀ u : ι, (∑ v : ι, if u ∈ T ∧ v ∈ T then A u v else 0) =
              if u ∈ T then ∑ v ∈ T, A u v else 0 := by
            intro u
            by_cases hu : u ∈ T
            · simp only [hu, true_and, ↓reduceIte, Finset.sum_ite_mem, Finset.univ_inter]
            · simp [hu]
          simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter]
        calc
          (∑ u : ι, ∑ v : ι, if u ∈ T ∧ v ∈ T then A u v else 0)
              = ∑ u ∈ T, ∑ v ∈ T, A u v := hfl_eq
          _ ≤ ∑ u ∈ T, ∑ _v ∈ T, M :=
            Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => (hE2 u v).trans hE2_le
          _ = (T.card : ℝ) ^ 2 * M := by
            simp [Finset.sum_const, nsmul_eq_mul, pow_two, mul_assoc]
      have hTnT : (∑ u : ι, ∑ v : ι, if u ∈ T ∧ v ∉ T then p v * A u v else 0) ≤
          (T.card : ℝ) * M := by
        have h1 : (∑ u : ι, ∑ v : ι, if u ∈ T ∧ v ∉ T then p v * A u v else 0) ≤
            ∑ u ∈ T, ∑ v : ι, p v * A u v := by
          have hrw : (∑ u : ι, ∑ v : ι, if u ∈ T ∧ v ∉ T then p v * A u v else 0) =
              ∑ u ∈ T, ∑ v : ι, if v ∉ T then p v * A u v else 0 := by
            have hstep : ∀ u : ι, (∑ v : ι, if u ∈ T ∧ v ∉ T then p v * A u v else 0) =
                if u ∈ T then ∑ v : ι, if v ∉ T then p v * A u v else 0 else 0 := by
              intro u
              by_cases hu : u ∈ T <;> simp [hu]
            simp_rw [hstep, Finset.sum_ite_mem, Finset.univ_inter]
          rw [hrw]
          refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
          split_ifs
          · exact mul_nonneg (hp0 v) (hA0 u v)
          · exact le_rfl
        calc
          _ ≤ ∑ u ∈ T, ∑ v : ι, p v * A u v := h1
          _ ≤ ∑ _u ∈ T, E1 := Finset.sum_le_sum fun u _ => hrow u
          _ = (T.card : ℝ) * E1 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (T.card : ℝ) * M := mul_le_mul_of_nonneg_left hE1_le (Nat.cast_nonneg _)
      have hnTT : (∑ u : ι, ∑ v : ι, if u ∉ T ∧ v ∈ T then p u * A u v else 0) ≤
          (T.card : ℝ) * M := by
        rw [Finset.sum_comm]
        have h1 : (∑ v : ι, ∑ u : ι, if u ∉ T ∧ v ∈ T then p u * A u v else 0) =
            ∑ v ∈ T, ∑ u : ι, if u ∉ T then p u * A u v else 0 := by
          have hstep : ∀ v : ι, (∑ u : ι, if u ∉ T ∧ v ∈ T then p u * A u v else 0) =
              if v ∈ T then ∑ u : ι, if u ∉ T then p u * A u v else 0 else 0 := by
            intro v
            by_cases hv : v ∈ T <;> simp [hv]
          simp_rw [hstep, Finset.sum_ite_mem, Finset.univ_inter]
        calc
          (∑ v : ι, ∑ u : ι, if u ∉ T ∧ v ∈ T then p u * A u v else 0)
              = ∑ v ∈ T, ∑ u : ι, if u ∉ T then p u * A u v else 0 := h1
          _ ≤ ∑ v ∈ T, ∑ u : ι, p u * A u v := by
            refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun u _ => ?_
            split_ifs
            · exact mul_nonneg (hp0 u) (hA0 u v)
            · exact le_rfl
          _ ≤ ∑ _v ∈ T, E1 := Finset.sum_le_sum fun v _ => hcol v
          _ = (T.card : ℝ) * E1 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (T.card : ℝ) * M := mul_le_mul_of_nonneg_left hE1_le (Nat.cast_nonneg _)
      have hnTnT : (∑ u : ι, ∑ v : ι, if u ∉ T ∧ v ∉ T then p u * p v * A u v else 0) ≤ M := by
        calc
          (∑ u : ι, ∑ v : ι, if u ∉ T ∧ v ∉ T then p u * p v * A u v else 0)
              ≤ ∑ u : ι, ∑ v : ι, p u * p v * A u v := by
                refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
                split_ifs
                · exact le_rfl
                · exact mul_nonneg (mul_nonneg (hp0 u) (hp0 v)) (hA0 u v)
          _ ≤ E0 := htot
          _ ≤ M := hE0_le
      calc
        _ ≤ (T.card : ℝ) ^ 2 * M + (T.card : ℝ) * M + (T.card : ℝ) * M + M :=
          add_le_add (add_le_add (add_le_add hTT hTnT) hnTT) hnTnT
        _ = ((T.card : ℝ) + 1) ^ 2 * M := by ring
    have hK_step :
        K * (((T.card : ℝ) + 1) ^ 2 * M) ≤
          ((T.card : ℝ) + 2 * ((m + 1 : ℕ) : ℝ)) ^ (2 * (m + 1)) * (∏ t ∈ T, p t) * M ^ (m + 1) := by
      have hT1_le : (T.card : ℝ) + 1 ≤ (T.card : ℝ) + 2 * ((m + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      have hsq : ((T.card : ℝ) + 1) ^ 2 ≤ ((T.card : ℝ) + 2 * ((m + 1 : ℕ) : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hT1_le 2
      calc
        K * (((T.card : ℝ) + 1) ^ 2 * M)
            = (((T.card : ℝ) + 2 * ((m + 1 : ℕ) : ℝ)) ^ (2 * m) * ((T.card : ℝ) + 1) ^ 2) *
                (∏ t ∈ T, p t) * (M ^ m * M) := by dsimp [K]; ring
        _ ≤ (((T.card : ℝ) + 2 * ((m + 1 : ℕ) : ℝ)) ^ (2 * m) *
                ((T.card : ℝ) + 2 * ((m + 1 : ℕ) : ℝ)) ^ 2) *
                (∏ t ∈ T, p t) * (M ^ m * M) := by
            gcongr
        _ = ((T.card : ℝ) + 2 * ((m + 1 : ℕ) : ℝ)) ^ (2 * (m + 1)) *
              (∏ t ∈ T, p t) * M ^ (m + 1) := by
            rw [← pow_add, ← pow_succ]
            ring_nf
    refine hbound1.trans ?_
    refine (mul_le_mul_of_nonneg_left hsum4 hK_nn).trans ?_
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using hK_step

theorem quad_score_tail {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (A : ι → ι → ℝ) (E0 E1 E2 threshold : ℝ) (m : ℕ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (hA0 : ∀ u v, 0 ≤ A u v) (hdiag : ∀ u, A u u = 0)
    (hE2 : ∀ u v, A u v ≤ E2)
    (hrow : ∀ u, ∑ v, p v * A u v ≤ E1)
    (hcol : ∀ v, ∑ u, p u * A u v ≤ E1)
    (htot : ∑ u, ∑ v, p u * p v * A u v ≤ E0)
    (hthresh : 0 < threshold) :
    (∑ x : ι → Bool, law p x * (if threshold ≤ quadScore A x then (1 : ℝ) else 0)) ≤
      (((2 * (m : ℝ)) ^ 2 * max E0 (max E1 E2)) / threshold) ^ m := by
  have hmom := quadratic_bernoulli_moment p A E0 E1 E2 hp0 hp1 hA0 hdiag hE2 hrow hcol htot m ∅
  simp only [Finset.card_empty, Nat.cast_zero, zero_add, Finset.prod_empty, mul_one,
    one_mul] at hmom
  have hpoint : ∀ x : ι → Bool,
      law p x * (if threshold ≤ quadScore A x then (1 : ℝ) else 0) ≤
        law p x * ((quadScore A x) ^ m / threshold ^ m) := by
    intro x
    refine mul_le_mul_of_nonneg_left ?_ (law_nonneg p hp0 hp1 x)
    split_ifs with hx
    · rw [one_le_div (pow_pos hthresh m)]
      exact pow_le_pow_left₀ hthresh.le hx m
    · exact div_nonneg (pow_nonneg (quadScore_nonneg A hA0 x) m) (pow_nonneg hthresh.le m)
  have hsum :
      (∑ x : ι → Bool, law p x * (if threshold ≤ quadScore A x then (1 : ℝ) else 0)) ≤
        (∑ x : ι → Bool, law p x * (quadScore A x) ^ m) / threshold ^ m := by
    calc
      _ ≤ ∑ x : ι → Bool, law p x * ((quadScore A x) ^ m / threshold ^ m) :=
        Finset.sum_le_sum fun x _ => hpoint x
      _ = ∑ x : ι → Bool, (law p x * (quadScore A x) ^ m) * (threshold ^ m)⁻¹ := by
        refine Finset.sum_congr rfl fun x _ => by ring
      _ = (∑ x : ι → Bool, law p x * (quadScore A x) ^ m) / threshold ^ m := by
        rw [← Finset.sum_mul, div_eq_mul_inv]
  refine hsum.trans ((div_le_div_of_nonneg_right hmom (pow_nonneg hthresh.le m)).trans_eq ?_)
  conv_rhs =>
    rw [div_pow, mul_pow, ← pow_mul]

end QuadraticMoment

section GoodEventClosure

def flipTrue {ι : Type*} [DecidableEq ι] (x : ι → Bool) (i : ι) : ι → Bool :=
  fun j => if j = i then true else x j

theorem bit_mono {a b : Bool} (h : a ≤ b) : bit a ≤ bit b := by
  cases a <;> cases b
  · simp [bit]
  · simp [bit]
  · exact absurd h (by decide)
  · simp [bit]

theorem bit_flipTrue {ι : Type*} [DecidableEq ι] (x : ι → Bool) (i j : ι) :
    bit (flipTrue x i j) ≤ bit (x j) + if j = i then 1 else 0 := by
  dsimp [flipTrue]
  split_ifs with hj
  · cases x j <;> simp [bit]
  · simp

theorem score_mono {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) {x y : ι → Bool} (hxy : ∀ i, x i ≤ y i) :
    score c x ≤ score c y := by
  unfold score
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (bit_mono (hxy i)) (hc i)

theorem score_flipTrue_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) (x : ι → Bool) (i : ι) :
    score c (flipTrue x i) ≤ score c x + c i := by
  unfold score
  calc
    ∑ j, c j * bit (flipTrue x i j)
        ≤ ∑ j, (c j * bit (x j) + if j = i then c i else 0) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have h1 := mul_le_mul_of_nonneg_left (bit_flipTrue x i j) (hc j)
          refine h1.trans_eq ?_
          split_ifs with hj <;> subst_vars <;> ring
    _ = score c x + c i := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp [score]

theorem quadScore_mono {ι : Type*} [Fintype ι]
    (A : ι → ι → ℝ) (hA : ∀ u v, 0 ≤ A u v) {x y : ι → Bool} (hxy : ∀ i, x i ≤ y i) :
    quadScore A x ≤ quadScore A y := by
  unfold quadScore
  refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
  have hbu : 0 ≤ bit (x u) := by cases x u <;> simp [bit]
  have hbxv : 0 ≤ bit (x v) := by cases x v <;> simp [bit]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (bit_mono (hxy u)) (hA u v))
    (bit_mono (hxy v)) hbxv (mul_nonneg (hA u v) (by cases y u <;> simp [bit]))

theorem quadScore_flipTrue_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → ι → ℝ) (hA : ∀ u v, 0 ≤ A u v) (hdiag : ∀ u, A u u = 0)
    (x : ι → Bool) (i : ι) :
    quadScore A (flipTrue x i) ≤ quadScore A x +
      (∑ v, A i v * bit (x v)) + (∑ u, A u i * bit (x u)) := by
  unfold quadScore
  have hpoint : ∀ u v : ι,
      A u v * bit (flipTrue x i u) * bit (flipTrue x i v) ≤
        A u v * bit (x u) * bit (x v) +
          (if u = i then A i v * bit (x v) else 0) +
          (if v = i then A u i * bit (x u) else 0) := by
    intro u v
    by_cases hu : u = i <;> by_cases hv : v = i
    · subst hu hv
      simp [hdiag]
    · subst hu
      have hfu : bit (flipTrue x u u) = 1 := by simp [flipTrue, bit]
      have hfv : bit (flipTrue x u v) = bit (x v) := by simp [flipTrue, hv]
      have hbx : 0 ≤ bit (x u) := by cases x u <;> simp [bit]
      have hbv : 0 ≤ bit (x v) := by cases x v <;> simp [bit]
      have h0 : 0 ≤ A u v * bit (x u) * bit (x v) :=
        mul_nonneg (mul_nonneg (hA u v) hbx) hbv
      simp only [hfu, hfv, hv, ↓reduceIte, mul_one, add_zero]
      linarith
    · subst hv
      have hfu : bit (flipTrue x v u) = bit (x u) := by simp [flipTrue, hu]
      have hfv : bit (flipTrue x v v) = 1 := by simp [flipTrue, bit]
      have hbx : 0 ≤ bit (x u) := by cases x u <;> simp [bit]
      have hbv : 0 ≤ bit (x v) := by cases x v <;> simp [bit]
      have h0 : 0 ≤ A u v * bit (x u) * bit (x v) :=
        mul_nonneg (mul_nonneg (hA u v) hbx) hbv
      simp only [hfu, hfv, hu, ↓reduceIte, mul_one, add_zero]
      linarith
    · have hfu : bit (flipTrue x i u) = bit (x u) := by simp [flipTrue, hu]
      have hfv : bit (flipTrue x i v) = bit (x v) := by simp [flipTrue, hv]
      simp [hfu, hfv, hu, hv]
  calc
    ∑ u, ∑ v, A u v * bit (flipTrue x i u) * bit (flipTrue x i v)
        ≤ ∑ u, ∑ v, (A u v * bit (x u) * bit (x v) +
            (if u = i then A i v * bit (x v) else 0) +
            (if v = i then A u i * bit (x u) else 0)) :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hpoint u v
    _ = (∑ u, ∑ v, A u v * bit (x u) * bit (x v)) +
          (∑ u, ∑ v, if u = i then A i v * bit (x v) else 0) +
          (∑ u, ∑ v, if v = i then A u i * bit (x u) else 0) := by
          simp_rw [Finset.sum_add_distrib]
    _ = (∑ u, ∑ v, A u v * bit (x u) * bit (x v)) +
          (∑ v, A i v * bit (x v)) + (∑ u, A u i * bit (x u)) := by
          congr 1
          · congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v _ => ?_
            simp
          · refine Finset.sum_congr rfl fun u _ => ?_
            simp

structure GoodSystem (ι : Type*) [Fintype ι] [DecidableEq ι] where
  numLin : ℕ
  linCoeff : Fin numLin → ι → ℝ
  linMax : Fin numLin → ℝ
  linThresh : Fin numLin → ℝ
  linCoeff_nonneg : ∀ k i, 0 ≤ linCoeff k i
  linCoeff_le : ∀ k i, linCoeff k i ≤ linMax k
  linMax_nonneg : ∀ k, 0 ≤ linMax k
  numQuad : ℕ
  quadMat : Fin numQuad → ι → ι → ℝ
  quadEntryMax : Fin numQuad → ℝ
  quadRowThresh : Fin numQuad → ℝ
  quadThresh : Fin numQuad → ℝ
  quadMat_nonneg : ∀ q u v, 0 ≤ quadMat q u v
  quadMat_diag : ∀ q u, quadMat q u u = 0
  quadMat_le : ∀ q u v, quadMat q u v ≤ quadEntryMax q
  quadEntryMax_nonneg : ∀ q, 0 ≤ quadEntryMax q
  quadRowThresh_nonneg : ∀ q, 0 ≤ quadRowThresh q

def FullGood {ι : Type*} [Fintype ι] [DecidableEq ι]
    (sys : GoodSystem ι) (x : ι → Bool) : Prop :=
  (∀ k, score (sys.linCoeff k) x ≤ sys.linThresh k) ∧
  (∀ q i, score (sys.quadMat q i) x ≤ sys.quadRowThresh q) ∧
  (∀ q j, score (fun i => sys.quadMat q i j) x ≤ sys.quadRowThresh q) ∧
  (∀ q, quadScore (sys.quadMat q) x ≤ sys.quadThresh q)

def TightenedGood {ι : Type*} [Fintype ι] [DecidableEq ι]
    (sys : GoodSystem ι) (x : ι → Bool) : Prop :=
  (∀ k, score (sys.linCoeff k) x ≤ sys.linThresh k - sys.linMax k) ∧
  (∀ q i, score (sys.quadMat q i) x ≤ sys.quadRowThresh q - sys.quadEntryMax q) ∧
  (∀ q j, score (fun i => sys.quadMat q i j) x ≤ sys.quadRowThresh q - sys.quadEntryMax q) ∧
  (∀ q, quadScore (sys.quadMat q) x ≤ sys.quadThresh q - 2 * sys.quadRowThresh q)

theorem fullGood_downClosed {ι : Type*} [Fintype ι] [DecidableEq ι]
    (sys : GoodSystem ι) {x y : ι → Bool} (hxy : ∀ i, x i ≤ y i) (hy : FullGood sys y) :
    FullGood sys x := by
  rcases hy with ⟨h1, h2, h3, h4⟩
  refine ⟨fun k => (score_mono _ (sys.linCoeff_nonneg k) hxy).trans (h1 k),
    fun q i => (score_mono _ (sys.quadMat_nonneg q i) hxy).trans (h2 q i),
    fun q j => (score_mono _ (fun i => sys.quadMat_nonneg q i j) hxy).trans (h3 q j),
    fun q => (quadScore_mono _ (sys.quadMat_nonneg q) hxy).trans (h4 q)⟩

theorem tightenedGood_downClosed {ι : Type*} [Fintype ι] [DecidableEq ι]
    (sys : GoodSystem ι) {x y : ι → Bool} (hxy : ∀ i, x i ≤ y i) (hy : TightenedGood sys y) :
    TightenedGood sys x := by
  rcases hy with ⟨h1, h2, h3, h4⟩
  refine ⟨fun k => (score_mono _ (sys.linCoeff_nonneg k) hxy).trans (h1 k),
    fun q i => (score_mono _ (sys.quadMat_nonneg q i) hxy).trans (h2 q i),
    fun q j => (score_mono _ (fun i => sys.quadMat_nonneg q i j) hxy).trans (h3 q j),
    fun q => (quadScore_mono _ (sys.quadMat_nonneg q) hxy).trans (h4 q)⟩

theorem tightenedGood_subset_fullGood {ι : Type*} [Fintype ι] [DecidableEq ι]
    (sys : GoodSystem ι) {x : ι → Bool} (hx : TightenedGood sys x) :
    FullGood sys x := by
  rcases hx with ⟨h1, h2, h3, h4⟩
  refine ⟨fun k => (h1 k).trans (sub_le_self _ (sys.linMax_nonneg k)),
    fun q i => (h2 q i).trans (sub_le_self _ (sys.quadEntryMax_nonneg q)),
    fun q j => (h3 q j).trans (sub_le_self _ (sys.quadEntryMax_nonneg q)),
    fun q => (h4 q).trans (sub_le_self _ (mul_nonneg (by norm_num) (sys.quadRowThresh_nonneg q)))⟩

theorem flipTrue_mem_fullGood {ι : Type*} [Fintype ι] [DecidableEq ι]
    (sys : GoodSystem ι) {x : ι → Bool} (hx : TightenedGood sys x) (i : ι) :
    FullGood sys (flipTrue x i) := by
  rcases hx with ⟨h1, h2, h3, h4⟩
  refine ⟨fun k => ?_, fun q u => ?_, fun q v => ?_, fun q => ?_⟩
  · have hstep := score_flipTrue_le (sys.linCoeff k) (sys.linCoeff_nonneg k) x i
    linarith [h1 k, sys.linCoeff_le k i]
  · have hstep := score_flipTrue_le (sys.quadMat q u) (sys.quadMat_nonneg q u) x i
    linarith [h2 q u, sys.quadMat_le q u i]
  · have hstep := score_flipTrue_le (fun u => sys.quadMat q u v)
      (fun u => sys.quadMat_nonneg q u v) x i
    linarith [h3 q v, sys.quadMat_le q i v]
  · have hstep := quadScore_flipTrue_le (sys.quadMat q) (sys.quadMat_nonneg q)
      (sys.quadMat_diag q) x i
    have hrow : (∑ v, sys.quadMat q i v * bit (x v)) ≤ sys.quadRowThresh q - sys.quadEntryMax q :=
      h2 q i
    have hcol : (∑ u, sys.quadMat q u i * bit (x u)) ≤ sys.quadRowThresh q - sys.quadEntryMax q :=
      h3 q i
    linarith [h4 q, sys.quadEntryMax_nonneg q]

open scoped Classical in
theorem not_tightenedGood_prob_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (sys : GoodSystem ι) (p : ι → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (linBound : Fin sys.numLin → ℝ)
    (rowBound : Fin sys.numQuad → ι → ℝ)
    (colBound : Fin sys.numQuad → ι → ℝ)
    (quadBound : Fin sys.numQuad → ℝ)
    (hlin : ∀ k, (∑ x : ι → Bool, law p x *
        (if sys.linThresh k - sys.linMax k ≤ score (sys.linCoeff k) x then (1 : ℝ) else 0)) ≤
      linBound k)
    (hrow : ∀ q i, (∑ x : ι → Bool, law p x *
        (if sys.quadRowThresh q - sys.quadEntryMax q ≤ score (sys.quadMat q i) x
         then (1 : ℝ) else 0)) ≤ rowBound q i)
    (hcol : ∀ q j, (∑ x : ι → Bool, law p x *
        (if sys.quadRowThresh q - sys.quadEntryMax q ≤ score (fun i => sys.quadMat q i j) x
         then (1 : ℝ) else 0)) ≤ colBound q j)
    (hquad : ∀ q, (∑ x : ι → Bool, law p x *
        (if sys.quadThresh q - 2 * sys.quadRowThresh q ≤ quadScore (sys.quadMat q) x
         then (1 : ℝ) else 0)) ≤ quadBound q) :
    (∑ x : ι → Bool, law p x * (if TightenedGood sys x then (0 : ℝ) else 1)) ≤
      (∑ k, linBound k) + (∑ q, ∑ i, rowBound q i) +
      (∑ q, ∑ j, colBound q j) + (∑ q, quadBound q) := by
  have hpoint : ∀ x : ι → Bool,
      (if TightenedGood sys x then (0 : ℝ) else 1) ≤
        (∑ k, if sys.linThresh k - sys.linMax k ≤ score (sys.linCoeff k) x then (1 : ℝ) else 0) +
        (∑ q, ∑ i, if sys.quadRowThresh q - sys.quadEntryMax q ≤ score (sys.quadMat q i) x
          then (1 : ℝ) else 0) +
        (∑ q, ∑ j, if sys.quadRowThresh q - sys.quadEntryMax q ≤ score (fun i => sys.quadMat q i j) x
          then (1 : ℝ) else 0) +
        (∑ q, if sys.quadThresh q - 2 * sys.quadRowThresh q ≤ quadScore (sys.quadMat q) x
          then (1 : ℝ) else 0) := by
    intro x
    by_cases hx : TightenedGood sys x
    · simp only [hx, ↓reduceIte]
      positivity
    · simp only [hx, ↓reduceIte]
      have hn1 : (0 : ℝ) ≤ ∑ k, if sys.linThresh k - sys.linMax k ≤ score (sys.linCoeff k) x
          then (1 : ℝ) else 0 := Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      have hn2 : (0 : ℝ) ≤ ∑ q, ∑ i, if sys.quadRowThresh q - sys.quadEntryMax q ≤ score (sys.quadMat q i) x
          then (1 : ℝ) else 0 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      have hn3 : (0 : ℝ) ≤ ∑ q, ∑ j, if sys.quadRowThresh q - sys.quadEntryMax q ≤ score (fun i => sys.quadMat q i j) x
          then (1 : ℝ) else 0 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      have hn4 : (0 : ℝ) ≤ ∑ q, if sys.quadThresh q - 2 * sys.quadRowThresh q ≤ quadScore (sys.quadMat q) x
          then (1 : ℝ) else 0 := Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      by_cases h1 : ∀ k, score (sys.linCoeff k) x ≤ sys.linThresh k - sys.linMax k
      · by_cases h2 : ∀ q i, score (sys.quadMat q i) x ≤ sys.quadRowThresh q - sys.quadEntryMax q
        · by_cases h3 : ∀ q j, score (fun i => sys.quadMat q i j) x ≤ sys.quadRowThresh q - sys.quadEntryMax q
          · have h4 : ∃ q, ¬ quadScore (sys.quadMat q) x ≤ sys.quadThresh q - 2 * sys.quadRowThresh q := by
              by_contra! hall
              exact hx ⟨h1, h2, h3, hall⟩
            rcases h4 with ⟨q, hq⟩
            have hqle : sys.quadThresh q - 2 * sys.quadRowThresh q ≤ quadScore (sys.quadMat q) x :=
              (lt_of_not_ge hq).le
            have hle : (1 : ℝ) ≤ ∑ q', if sys.quadThresh q' - 2 * sys.quadRowThresh q' ≤ quadScore (sys.quadMat q') x
                then (1 : ℝ) else 0 :=
              (by simp [hqle] : (1 : ℝ) = if sys.quadThresh q - 2 * sys.quadRowThresh q ≤ quadScore (sys.quadMat q) x
                  then (1 : ℝ) else 0).trans_le
                (Finset.single_le_sum (f := fun q' =>
                  if sys.quadThresh q' - 2 * sys.quadRowThresh q' ≤ quadScore (sys.quadMat q') x then (1 : ℝ) else 0)
                  (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ q))
            linarith only [hle, hn1, hn2, hn3]
          · obtain ⟨q, j, hqj⟩ : ∃ q j, ¬ score (fun i => sys.quadMat q i j) x ≤ sys.quadRowThresh q - sys.quadEntryMax q := by
              by_contra! hall
              exact h3 hall
            have hqj_le : sys.quadRowThresh q - sys.quadEntryMax q ≤ score (fun i => sys.quadMat q i j) x :=
              (lt_of_not_ge hqj).le
            have hqj' : (1 : ℝ) ≤ ∑ j', if sys.quadRowThresh q - sys.quadEntryMax q ≤ score (fun i => sys.quadMat q i j') x
                then (1 : ℝ) else 0 :=
              (by simp [hqj_le] : (1 : ℝ) = if sys.quadRowThresh q - sys.quadEntryMax q ≤ score (fun i => sys.quadMat q i j) x
                  then (1 : ℝ) else 0).trans_le
                (Finset.single_le_sum (f := fun j' =>
                  if sys.quadRowThresh q - sys.quadEntryMax q ≤ score (fun i => sys.quadMat q i j') x then (1 : ℝ) else 0)
                  (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ j))
            have hq' : (1 : ℝ) ≤ ∑ q', ∑ j',
                if sys.quadRowThresh q' - sys.quadEntryMax q' ≤ score (fun i => sys.quadMat q' i j') x then (1 : ℝ) else 0 :=
              hqj'.trans (Finset.single_le_sum (f := fun q' => ∑ j',
                if sys.quadRowThresh q' - sys.quadEntryMax q' ≤ score (fun i => sys.quadMat q' i j') x then (1 : ℝ) else 0)
                (fun q' _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ q))
            linarith only [hq', hn1, hn2, hn4]
        · obtain ⟨q, i, hqi⟩ : ∃ q i, ¬ score (sys.quadMat q i) x ≤ sys.quadRowThresh q - sys.quadEntryMax q := by
            by_contra! hall
            exact h2 hall
          have hqi_le : sys.quadRowThresh q - sys.quadEntryMax q ≤ score (sys.quadMat q i) x :=
            (lt_of_not_ge hqi).le
          have hqi' : (1 : ℝ) ≤ ∑ i', if sys.quadRowThresh q - sys.quadEntryMax q ≤ score (sys.quadMat q i') x
              then (1 : ℝ) else 0 :=
            (by simp [hqi_le] : (1 : ℝ) = if sys.quadRowThresh q - sys.quadEntryMax q ≤ score (sys.quadMat q i) x
                then (1 : ℝ) else 0).trans_le
              (Finset.single_le_sum (f := fun i' =>
                if sys.quadRowThresh q - sys.quadEntryMax q ≤ score (sys.quadMat q i') x then (1 : ℝ) else 0)
                (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ i))
          have hq' : (1 : ℝ) ≤ ∑ q', ∑ i',
              if sys.quadRowThresh q' - sys.quadEntryMax q' ≤ score (sys.quadMat q' i') x then (1 : ℝ) else 0 :=
            hqi'.trans (Finset.single_le_sum (f := fun q' => ∑ i',
              if sys.quadRowThresh q' - sys.quadEntryMax q' ≤ score (sys.quadMat q' i') x then (1 : ℝ) else 0)
              (fun q' _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ q))
          linarith only [hq', hn1, hn3, hn4]
      · obtain ⟨k, hk⟩ : ∃ k, ¬ score (sys.linCoeff k) x ≤ sys.linThresh k - sys.linMax k := by
          by_contra! hall
          exact h1 hall
        have hk_le : sys.linThresh k - sys.linMax k ≤ score (sys.linCoeff k) x :=
          (lt_of_not_ge hk).le
        have hle : (1 : ℝ) ≤ ∑ k', if sys.linThresh k' - sys.linMax k' ≤ score (sys.linCoeff k') x
            then (1 : ℝ) else 0 :=
          (by simp [hk_le] : (1 : ℝ) = if sys.linThresh k - sys.linMax k ≤ score (sys.linCoeff k) x
              then (1 : ℝ) else 0).trans_le
            (Finset.single_le_sum (f := fun k' =>
              if sys.linThresh k' - sys.linMax k' ≤ score (sys.linCoeff k') x then (1 : ℝ) else 0)
              (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ k))
        linarith only [hle, hn2, hn3, hn4]
  have hsum_le :
      (∑ x : ι → Bool, law p x * (if TightenedGood sys x then (0 : ℝ) else 1)) ≤
        (∑ k, ∑ x : ι → Bool, law p x *
          (if sys.linThresh k - sys.linMax k ≤ score (sys.linCoeff k) x then (1 : ℝ) else 0)) +
        (∑ q, ∑ i, ∑ x : ι → Bool, law p x *
          (if sys.quadRowThresh q - sys.quadEntryMax q ≤ score (sys.quadMat q i) x then (1 : ℝ) else 0)) +
        (∑ q, ∑ j, ∑ x : ι → Bool, law p x *
          (if sys.quadRowThresh q - sys.quadEntryMax q ≤ score (fun i => sys.quadMat q i j) x then (1 : ℝ) else 0)) +
        (∑ q, ∑ x : ι → Bool, law p x *
          (if sys.quadThresh q - 2 * sys.quadRowThresh q ≤ quadScore (sys.quadMat q) x then (1 : ℝ) else 0)) := by
    calc
      (∑ x : ι → Bool, law p x * (if TightenedGood sys x then (0 : ℝ) else 1))
          ≤ ∑ x : ι → Bool, law p x *
              ((∑ k, if sys.linThresh k - sys.linMax k ≤ score (sys.linCoeff k) x then (1 : ℝ) else 0) +
               (∑ q, ∑ i, if sys.quadRowThresh q - sys.quadEntryMax q ≤ score (sys.quadMat q i) x
                 then (1 : ℝ) else 0) +
               (∑ q, ∑ j, if sys.quadRowThresh q - sys.quadEntryMax q ≤ score (fun i => sys.quadMat q i j) x
                 then (1 : ℝ) else 0) +
               (∑ q, if sys.quadThresh q - 2 * sys.quadRowThresh q ≤ quadScore (sys.quadMat q) x
                 then (1 : ℝ) else 0)) :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpoint x) (law_nonneg p hp0 hp1 x)
      _ = _ := by
          simp only [mul_add, Finset.sum_add_distrib]
          congr 1
          · congr 1
            · congr 1
              · simp_rw [Finset.mul_sum]; exact Finset.sum_comm
              · simp_rw [Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun q _ => Finset.sum_comm
            · simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun q _ => Finset.sum_comm
          · simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  refine hsum_le.trans ?_
  refine add_le_add (add_le_add (add_le_add
    (Finset.sum_le_sum fun k _ => hlin k)
    (Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun i _ => hrow q i))
    (Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun j _ => hcol q j))
    (Finset.sum_le_sum fun q _ => hquad q)

end GoodEventClosure

end GammaMinusOneTail

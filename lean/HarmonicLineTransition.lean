import Tier1SurvivalODE
import UniqueLineActivation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! Lemma 3.1 and the ideal Poisson step in Lemma 3.2 of the manuscript.
The finite Bernoulli probability estimates enter through explicit error terms. -/

namespace NoThreeInLine.HarmonicLine

open Bench.Tier1ODE
open Filter
open scoped Topology

theorem hasDerivAt_mu (u : ℝ) : HasDerivAt mu (psi u) u := by
  unfold mu psi
  convert (hasDerivAt_const u (2 : ℝ)).sub
    (((hasDerivAt_const u (2 : ℝ)).add (hasDerivAt_id u)).mul
      ((hasDerivAt_id u).neg.exp)) using 1
  · ext x
    simp [Pi.sub_apply, Pi.mul_apply, Pi.add_apply, Pi.neg_apply]
  · simp [Pi.add_apply, Pi.neg_apply]
    ring

theorem hasDerivAt_psi (u : ℝ) : HasDerivAt psi (-u * Real.exp (-u)) u := by
  unfold psi
  convert (((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id u)).mul
    ((hasDerivAt_id u).neg.exp)) using 1
  · ext x
    simp [Pi.mul_apply, Pi.add_apply, Pi.neg_apply]
  · simp [Pi.add_apply, Pi.neg_apply]
    ring

/-- The unnormalised survival weight with remaining Poisson time `t`.
States at and above two are absorbing for the open-vertex calculation. -/
noncomputable def survival (s : ℕ) (t : ℝ) : ℝ :=
  match s with
  | 0 => (1 + t) * Real.exp (-t)
  | 1 => Real.exp (-t)
  | _ + 2 => 0

/-- Normalisation by the deterministic compensator, with horizon time `uStar`. -/
noncomputable def harmonic (s : ℕ) (u uStar : ℝ) : ℝ :=
  survival s (uStar - u) * psi u / psi uStar

theorem psi_pos {u : ℝ} (hu : 0 ≤ u) : 0 < psi u := by
  unfold psi
  exact mul_pos (by linarith) (Real.exp_pos _)

theorem strictMonoOn_mu : StrictMonoOn mu (Set.Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici (0 : ℝ))
  · exact (continuous_iff_continuousAt.mpr fun u => (hasDerivAt_mu u).continuousAt).continuousOn
  · intro u hu
    rw [(hasDerivAt_mu u).deriv]
    exact psi_pos (interior_subset hu)

theorem tendsto_mu_atTop : Tendsto mu atTop (𝓝 2) := by
  have h1 := Real.tendsto_exp_neg_atTop_nhds_zero
  have h2 : Tendsto (fun u : ℝ => u * Real.exp (-u)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have hz : Tendsto (fun u : ℝ => 2 * Real.exp (-u) + u * Real.exp (-u)) atTop (𝓝 0) := by
    simpa using (h1.const_mul (2 : ℝ)).add h2
  have hConst : Tendsto (fun _ : ℝ => (2 : ℝ)) atTop (𝓝 2) := tendsto_const_nhds
  change Tendsto (fun u : ℝ => 2 - (2 + u) * Real.exp (-u)) atTop (𝓝 2)
  simpa only [add_mul, sub_zero] using hConst.sub hz

/-- For each allowed load the implicit short-line clock is uniquely defined. -/
theorem existsUnique_clock (load : ℝ) (h0 : 0 ≤ load) (h2 : load < 2) :
    ∃! u : ℝ, 0 ≤ u ∧ mu u = load := by
  have hEventually : ∀ᶠ u in atTop, load < mu u :=
    tendsto_mu_atTop.eventually (lt_mem_nhds h2)
  obtain ⟨M, hM⟩ := eventually_atTop.mp hEventually
  let b := max M 0
  have hb0 : 0 ≤ b := le_max_right _ _
  have hload : load ∈ Set.Icc (mu 0) (mu b) := by
    constructor
    · simpa [mu] using h0
    · exact (hM b (le_max_left _ _)).le
  have hCont : ContinuousOn mu (Set.Icc 0 b) :=
    (continuous_iff_continuousAt.mpr fun u => (hasDerivAt_mu u).continuousAt).continuousOn
  obtain ⟨u, hu, huEq⟩ := intermediate_value_Icc hb0 hCont hload
  refine ⟨u, ⟨hu.1, huEq⟩, ?_⟩
  intro v hv
  exact strictMonoOn_mu.injOn hv.1 hu.1 (hv.2.trans huEq.symm)

theorem survival_pos {s : ℕ} (hs : s < 2) {t : ℝ} (ht : 0 ≤ t) :
    0 < survival s t := by
  interval_cases s
  · exact mul_pos (by linarith) (Real.exp_pos _)
  · exact Real.exp_pos _

theorem harmonic_zero (u uStar : ℝ) (huStar : 0 ≤ uStar) :
    harmonic 0 u uStar = (1 + u) * (1 + (uStar - u)) / (1 + uStar) := by
  have hexp : Real.exp (-(uStar - u)) * Real.exp (-u) = Real.exp (-uStar) := by
    rw [← Real.exp_add, show -(uStar - u) + -u = -uStar by ring]
  unfold harmonic survival psi
  rewrite [show
    (1 + (uStar - u)) * Real.exp (-(uStar - u)) * ((1 + u) * Real.exp (-u)) =
      ((1 + u) * (1 + (uStar - u))) *
        (Real.exp (-(uStar - u)) * Real.exp (-u)) by ring, hexp]
  have hsum : 1 + uStar ≠ 0 := by linarith
  field_simp [hsum, Real.exp_ne_zero]

theorem harmonic_one (u uStar : ℝ) (huStar : 0 ≤ uStar) :
    harmonic 1 u uStar = (1 + u) / (1 + uStar) := by
  have hexp : Real.exp (-(uStar - u)) * Real.exp (-u) = Real.exp (-uStar) := by
    rw [← Real.exp_add, show -(uStar - u) + -u = -uStar by ring]
  unfold harmonic survival psi
  rewrite [show Real.exp (-(uStar - u)) * ((1 + u) * Real.exp (-u)) =
      (1 + u) * (Real.exp (-(uStar - u)) * Real.exp (-u)) by ring, hexp]
  have hsum : 1 + uStar ≠ 0 := by linarith
  field_simp [hsum, Real.exp_ne_zero]

/-- A Poisson step of duration `d` followed by remaining time `t`.
Two or more new points always give zero weight. -/
theorem ideal_step (s : ℕ) (d t : ℝ) :
    Real.exp (-d) * survival s t + (d * Real.exp (-d)) * survival (s + 1) t =
      survival s (d + t) := by
  have hexp : Real.exp (-(d + t)) = Real.exp (-d) * Real.exp (-t) := by
    rw [neg_add, Real.exp_add]
  rcases s with _ | _ | s
  · simp only [survival, hexp]
    ring
  · simp only [survival, hexp, mul_zero, add_zero]
  · simp [survival]

theorem compensated_ideal_step (s : ℕ) {u v uStar : ℝ} (hv : 0 ≤ v) :
    (Real.exp (-(v - u)) * harmonic s v uStar +
      (v - u) * Real.exp (-(v - u)) * harmonic (s + 1) v uStar) *
        (psi u / psi v) = harmonic s u uStar := by
  have h := ideal_step s (v - u) (uStar - v)
  rw [show v - u + (uStar - v) = uStar - u by ring] at h
  unfold harmonic
  calc
    _ = (Real.exp (-(v - u)) * survival s (uStar - v) +
        (v - u) * Real.exp (-(v - u)) * survival (s + 1) (uStar - v)) *
        (psi u / psi uStar) := by field_simp [ne_of_gt (psi_pos hv)]
    _ = _ := by rw [h, mul_div_assoc]

/-- Transfer to the finite Bernoulli step using its probabilities of zero and one hit.
This bound accounts for both error terms without a hidden independence assumption. -/
theorem step_error (s : ℕ) (d t pZero pOne eZero eOne : ℝ)
    (hZero : |pZero - Real.exp (-d)| ≤ eZero)
    (hOne : |pOne - d * Real.exp (-d)| ≤ eOne) :
    |pZero * survival s t + pOne * survival (s + 1) t - survival s (d + t)| ≤
      eZero * |survival s t| + eOne * |survival (s + 1) t| := by
  rw [← ideal_step s d t]
  rw [show pZero * survival s t + pOne * survival (s + 1) t -
    (Real.exp (-d) * survival s t + d * Real.exp (-d) * survival (s + 1) t) =
      (pZero - Real.exp (-d)) * survival s t +
        (pOne - d * Real.exp (-d)) * survival (s + 1) t by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right hZero (abs_nonneg _))
    (mul_le_mul_of_nonneg_right hOne (abs_nonneg _))

private theorem exp_neg_sub_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.exp (-x) - Real.exp (-y) ≤ y - x := by
  have hx' : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  have ht : 0 ≤ y - x := sub_nonneg.mpr hxy
  have he := Real.add_one_le_exp (-(y - x))
  rw [show Real.exp (-y) = Real.exp (-x) * Real.exp (-(y - x)) by
    rw [← Real.exp_add]
    congr 1
    ring]
  calc
    _ = Real.exp (-x) * (1 - Real.exp (-(y - x))) := by ring
    _ ≤ Real.exp (-x) * (y - x) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.exp_nonneg _)
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hx' ht

theorem exp_neg_error {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-x) - Real.exp (-y)| ≤ |x - y| := by
  rcases le_total x y with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg h))),
      abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    exact exp_neg_sub_le hx h
  · rw [abs_sub_comm (Real.exp (-x)), abs_sub_comm x]
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg h))),
      abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    exact exp_neg_sub_le hy h

theorem exp_one_hit_error {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |x * Real.exp (-x) - y * Real.exp (-y)| ≤ (1 + y) * |x - y| := by
  rw [show x * Real.exp (-x) - y * Real.exp (-y) =
      (x - y) * Real.exp (-x) + y * (Real.exp (-x) - Real.exp (-y)) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (Real.exp_nonneg _), abs_of_nonneg hy]
  calc
    _ ≤ |x - y| * 1 + y * |x - y| := add_le_add
      (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (exp_neg_error hx hy) hy)
    _ = _ := by ring

theorem survival_abs_le_one (s : ℕ) {t : ℝ} (ht : 0 ≤ t) : |survival s t| ≤ 1 := by
  rcases s with _ | _ | s
  · have hpos : 0 ≤ 1 + t := by linarith
    rw [survival, abs_of_nonneg (mul_nonneg hpos (Real.exp_nonneg _))]
    calc
      _ ≤ Real.exp t * Real.exp (-t) :=
        mul_le_mul_of_nonneg_right (by simpa [add_comm] using Real.add_one_le_exp t)
          (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  · simpa [survival, abs_of_nonneg (Real.exp_nonneg _)] using
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  · simp [survival]

open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- A finite Bernoulli step with mean `m` in place of the planned Poisson step
of duration `d`, with explicit absolute drift before compensator normalisation. -/
theorem bernoulli_step_error {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → Set.Icc (0 : ℝ) 1) (C : Finset ι) (s : ℕ) {d t : ℝ}
    (hd : 0 ≤ d) (ht : 0 ≤ t) :
    let μ := Measure.pi (fun z => bernoulliMeasure true false (p z))
    let m := ∑ z ∈ C, (p z : ℝ)
    |μ.real {ω | ∀ z ∈ C, ω z = false} * survival s t +
      μ.real (⋃ u ∈ C, Activation.uniqueHit C u) * survival (s + 1) t - survival s (d + t)| ≤
      2 * m ^ 2 + (2 + d) * |m - d| := by
  intro μ m
  have hm : 0 ≤ m := Finset.sum_nonneg fun z _ => (p z).2.1
  obtain ⟨h0, h1⟩ := Activation.hit_probabilities_poisson_error p C
  have combine (a b c e f : ℝ) (hab : |a - b| ≤ e) (hbc : |b - c| ≤ f) :
      |a - c| ≤ e + f := by
    rw [show a - c = (a - b) + (b - c) by ring]
    exact (abs_add_le ..).trans (add_le_add hab hbc)
  have h0' := combine _ _ _ _ _ h0 (exp_neg_error hm hd)
  have h1' := combine _ _ _ _ _ h1 (exp_one_hit_error hm hd)
  apply (step_error s d t _ _ _ _ h0' h1').trans
  have hE0 : 0 ≤ m ^ 2 + |m - d| := by positivity
  have hE1 : 0 ≤ m ^ 2 + (1 + d) * |m - d| := by positivity
  calc
    _ ≤ (m ^ 2 + |m - d|) * 1 + (m ^ 2 + (1 + d) * |m - d|) * 1 :=
      add_le_add (mul_le_mul_of_nonneg_left (survival_abs_le_one s ht) hE0)
        (mul_le_mul_of_nonneg_left (survival_abs_le_one (s + 1) ht) hE1)
    _ = _ := by ring

end NoThreeInLine.HarmonicLine

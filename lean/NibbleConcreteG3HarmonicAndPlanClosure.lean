import NibbleClockHorizonClosure

/-! Concrete §4.4–4.6 closures on `certifiedPlan cutoff0 eta0 n` / `certifiedSchedule cutoff0 eta0 n`:
1. `sMed_certified_plan_moment_le` and `sMed_certified_plan_log_tail_le`: connects
   `certifiedPlan_radon_square_load_le` and `med_load_sum_le` into `sMed_certified_log_tail_le`.
2. `certifiedPlan_phiProduct_bounds`: specializes `NibblePhiBounds.phiProduct_bounds`
   to `certifiedPlan cutoff0 eta0 n` with uniform clock horizon `UShort`.
3. `certifiedPlan_sampling_of_longSurvival`: connects `certified_sampling_eq_ratio` with
   `eventually_certifiedSchedule_shortSurvival_lower` and a `longSurvival` lower bound. -/

open GridLineSupports RawNibbleProcess RawNibbleLaw
open NibbleClockWeights NibbleDirectionSupports NibblePhiBounds NibbleGammaEventOne
open NibbleConcreteInstantiation CertificateScheduleSetup CertificateRectangleSchedule
open NibbleMedDirectionBudget NibbleMedFirstHitLoad NibbleConcreteG1G2G3G4Defs
open NibbleCertifiedLineLoad NibbleShortSurvivalClosure NibbleConcreteG3G4Closure
open NibbleClockHorizonClosure NibblePlanBounds NibblePlanSubdivision
open NibbleRectanglePlan NibbleMedInputs
open Filter
open scoped BigOperators Classical

namespace NibbleConcreteG3HarmonicAndPlanClosure

private theorem certifiedPlan_increment_nonneg_aux (A : ℕ) (η : ℝ) (n j : ℕ) :
    0 ≤ (certifiedPlan A η n).increment j :=
  makePlan_increment_nonneg n A _
    (all_round_densities_nonneg _ _
      (latticeStages_density_nonneg _ n certifiedStages_density_nonneg)) j

section G3RadonMomentAndTail

noncomputable def medMomentMain (n q : ℕ) (K : ℝ) (floor : ℕ → ℝ) : ℝ :=
  (1 + eta0 / 100) *
    (K * (8 * densityBound0 ^ 2 * (Real.log (max cutoff0 (aStar0 n) : ℝ) + 1)) +
      (8 * densityBound0 * (aStar0 n : ℝ)) *
        ∑ r ∈ Finset.range q, (certifiedPlan cutoff0 eta0 n).increment r * floor r)

theorem sMed_certified_plan_moment_le {n : ℕ} (hn : 1 ≤ n) (q : ℕ) (v : Point)
    (k floor : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hk : ∀ r < q, 0 ≤ k r ∧ k r ≤ K) (hf : ∀ r < q, 0 ≤ floor r) :
    let plan := certifiedPlan cutoff0 eta0 n
    let D := (shortDirections (aStar0 n)).filter (fun d => cutoff0 < directionSize d)
    (∑ r ∈ Finset.range q, ∑ d ∈ D, (Real.exp (medTheta * futureLoad plan q r v d) - 1) *
        g3HitCap plan v k floor r d) ≤
      medTheta * medMomentMain n q K floor := by
  intro plan D
  have hinc : ∀ r, 0 ≤ plan.increment r := fun r => certifiedPlan_increment_nonneg_aux cutoff0 eta0 n r
  have hmom := sMed_certified_moment_le hn q v k floor K hK hinc hk hf
  have hsq := certifiedPlan_radon_square_load_le hn q v
  have hsum := med_load_sum_le hn q v
  have htheta : 0 ≤ (1 + eta0 / 100) * medTheta := by
    have h1 : 0 ≤ 1 + eta0 / 100 := by norm_num [eta0]
    exact mul_nonneg h1 medTheta_pos.le
  have hfloor_sum : 0 ≤ ∑ r ∈ Finset.range q, plan.increment r * floor r :=
    Finset.sum_nonneg fun r hr => mul_nonneg (hinc r) (hf r (Finset.mem_range.mp hr))
  have haStar : 0 ≤ 8 * densityBound0 * (aStar0 n : ℝ) := by
    have hB : 0 ≤ densityBound0 := by norm_num [densityBound0]
    positivity
  have hKhalf : 0 ≤ K * (1 / 2 : ℝ) := by positivity
  refine hmom.trans ?_
  calc
    ((1 + eta0 / 100) * medTheta) *
        (K * (1 / 2 : ℝ) * (∑ d ∈ D, load plan v d q ^ 2) +
          (∑ d ∈ D, load plan v d q) * ∑ r ∈ Finset.range q, plan.increment r * floor r)
        ≤ ((1 + eta0 / 100) * medTheta) *
            (K * (1 / 2 : ℝ) * (16 * densityBound0 ^ 2 * (Real.log (max cutoff0 (aStar0 n) : ℝ) + 1)) +
              (8 * densityBound0 * (aStar0 n : ℝ)) * ∑ r ∈ Finset.range q, plan.increment r * floor r) := by
          refine mul_le_mul_of_nonneg_left ?_ htheta
          exact add_le_add
            (mul_le_mul_of_nonneg_left hsq hKhalf)
            (mul_le_mul_of_nonneg_right hsum hfloor_sum)
    _ = medTheta * medMomentMain n q K floor := by
          dsimp [medMomentMain, plan]
          ring

theorem sMed_certified_plan_log_tail_le {n : ℕ} (hn : 1 ≤ n) (q : ℕ) (v : Point)
    (active : ℕ → State → Prop) (k floor : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hk : ∀ r, 0 ≤ k r) (hkK : ∀ r < q, k r ≤ K) (hf : ∀ r, 0 ≤ floor r)
    (hactive : ∀ r s bits, active (r + 1) (transition (certifiedSchedule cutoff0 eta0 n) r s bits) →
      active r s)
    (hG3 : ∀ r < q, ∀ s,
      Reachable (certifiedSchedule cutoff0 eta0 n) r 0 initial s → active r s →
      ∀ d ∈ (shortDirections (aStar0 n)).filter (fun d => cutoff0 < directionSize d),
        (lineVertices (certifiedPlan cutoff0 eta0 n).grid v d ∩ s.raw).card ≤ 1 →
        hittingWeight (certifiedSchedule cutoff0 eta0 n) r s
            (lineVertices (certifiedPlan cutoff0 eta0 n).grid v d) ≤
          k r * ((lineVertices ((certifiedPlan cutoff0 eta0 n).grid ∩
            (certifiedPlan cutoff0 eta0 n).rectangle r) v d).card : ℝ) /
            (certifiedPlan cutoff0 eta0 n).side + floor r) :
    expectationFrom (certifiedSchedule cutoff0 eta0 n) (fun out =>
      if active q out ∧ medMomentMain n q K floor + eta0 / 25 * Real.log n ≤
        ∑ d ∈ (shortDirections (aStar0 n)).filter (fun d => cutoff0 < directionSize d),
          singleHitLoad (certifiedPlan cutoff0 eta0 n) q v d out
      then (1 : ℝ) else 0) q 0 initial ≤ (n : ℝ) ^ (-20 : ℝ) := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hinc : ∀ r, 0 ≤ (certifiedPlan cutoff0 eta0 n).increment r :=
    fun r => certifiedPlan_increment_nonneg_aux cutoff0 eta0 n r
  have hbudget := sMed_certified_plan_moment_le hn q v k floor K hK
    (fun r hr => ⟨hk r, hkK r hr⟩) (fun r _ => hf r)
  have hcut : (certifiedPlan cutoff0 eta0 n).cutoff = cutoff0 := rfl
  have hsched : schedule (certifiedPlan cutoff0 eta0 n) = certifiedSchedule cutoff0 eta0 n := rfl
  have htail := sMed_certified_log_tail_le (certifiedPlan cutoff0 eta0 n) q (aStar0 n) v
    active k floor (n : ℝ) (medMomentMain n q K floor) 0 hnR hinc hk hf
    hactive
    (by simpa only [hcut, hsched] using hG3)
    (by simpa only [hcut, add_zero] using hbudget)
  simpa only [hcut, hsched, Real.exp_zero, one_mul] using htail

end G3RadonMomentAndTail

section PhiProductClosure

private theorem certifiedPlan_phiProduct_bounds_at (A n q horizon : ℕ)
    (hA : 20000 ≤ A) (hn : A ≤ n) (hq : q ≤ horizon)
    (v : Point) (hitCount : Point → ℕ)
    (hs : ∀ d ∈ shortDirections A, hitCount d < 2) :
    ((1 + UShort) ^ (shortDirections A).card)⁻¹ ≤
        phiProduct (certifiedPlan A eta0 n) q horizon v hitCount ∧
      phiProduct (certifiedPlan A eta0 n) q horizon v hitCount ≤
        (1 + UShort) ^ (shortDirections A).card := by
  have hU0 : 0 ≤ UShort := by
    unfold UShort
    have hinv : (1 : ℝ) ≤ 1 / cShortGap := by
      unfold cShortGap
      norm_num
    exact mul_nonneg (by norm_num) (Real.log_nonneg hinv)
  have hinc : ∀ j < horizon, 0 ≤ (certifiedPlan A eta0 n).increment j :=
    fun j _ => certifiedPlan_increment_nonneg_aux A eta0 n j
  have hlt2 : ∀ d ∈ shortDirections A, load (certifiedPlan A eta0 n) v d horizon < 2 := by
    intro d hd
    have hgap : load (certifiedPlan A eta0 n) v d horizon ≤ 2 - 2 * cShortGap :=
      certifiedPlan_load_le_gap_at hA hn v d hd
    have hc : 0 < 2 * cShortGap := by linarith [cShortGap_pos]
    exact hgap.trans_lt (by linarith)
  have hU : ∀ d ∈ shortDirections A, clock (load (certifiedPlan A eta0 n) v d horizon) ≤ UShort := by
    intro d hd
    obtain ⟨hsize, hprim, horient⟩ := mem_shortDirections_iff.mp hd
    exact certifiedPlan_clock_le_U_at A n horizon hA hn v d hsize hprim horient
  exact phiProduct_bounds (certifiedPlan A eta0 n) q horizon v hitCount hU0 hq hinc hlt2 hU hs

theorem certifiedPlan_phiProduct_bounds {n q horizon : ℕ}
    (hn : cutoff0 ≤ n) (hq : q ≤ horizon) (v : Point) (hitCount : Point → ℕ)
    (hs : ∀ d ∈ shortDirections cutoff0, hitCount d < 2) :
    ((1 + UShort) ^ (shortDirections cutoff0).card)⁻¹ ≤
        phiProduct (certifiedPlan cutoff0 eta0 n) q horizon v hitCount ∧
      phiProduct (certifiedPlan cutoff0 eta0 n) q horizon v hitCount ≤
        (1 + UShort) ^ (shortDirections cutoff0).card :=
  certifiedPlan_phiProduct_bounds_at cutoff0 n q horizon (by norm_num [cutoff0]) hn hq v hitCount hs

end PhiProductClosure

section LongSurvivalAndSamplingClosure

theorem certifiedPlan_sampling_of_longSurvival (n t : ℕ) (s : State) (v : Point)
    (hn : 1 ≤ (n : ℝ)) (hv : v ∈ candidates (certifiedSchedule cutoff0 eta0 n) t s)
    {c_short : ℝ} (hc_short : c_short ≤ (certifiedSchedule cutoff0 eta0 n).shortSurvival t v)
    (hshort_pos : 0 < c_short)
    (hlong : (n : ℝ) ^ (-((249 : ℝ) / 250) - eta0 / 10) / c_short ≤ s.longSurvival v) :
    sampling (certifiedSchedule cutoff0 eta0 n) t s v =
        (certifiedSchedule cutoff0 eta0 n).increment t /
          ((n : ℝ) * compensator (certifiedSchedule cutoff0 eta0 n) t s v) ∧
      sampling (certifiedSchedule cutoff0 eta0 n) t s v ≤ (n : ℝ) ^ (-(11 * eta0 / 10)) := by
  have hlong_nn : 0 ≤ s.longSurvival v :=
    (div_nonneg (Real.rpow_nonneg (by linarith) _) hshort_pos.le).trans hlong
  have hZ : (n : ℝ) ^ (-((249 : ℝ) / 250) - eta0 / 10) ≤
      compensator (certifiedSchedule cutoff0 eta0 n) t s v := by
    unfold compensator
    calc
      (n : ℝ) ^ (-((249 : ℝ) / 250) - eta0 / 10)
          = c_short * ((n : ℝ) ^ (-((249 : ℝ) / 250) - eta0 / 10) / c_short) := by
            field_simp [hshort_pos.ne']
      _ ≤ (certifiedSchedule cutoff0 eta0 n).shortSurvival t v * s.longSurvival v :=
            mul_le_mul hc_short hlong ((div_nonneg (Real.rpow_nonneg (by linarith) _) hshort_pos.le))
              (hshort_pos.le.trans hc_short)
  exact certified_sampling_eq_ratio n t s v hn hv hZ

end LongSurvivalAndSamplingClosure

end NibbleConcreteG3HarmonicAndPlanClosure

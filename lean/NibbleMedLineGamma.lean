import UniqueLineActivation
import NibbleGammaEventOne
import NibbleCertifiedLineLoad
import NibbleConcreteG1G2G3G4Defs
import NibbleMedDirectionBudget
import NibblePlanBounds

/-! Medium-direction line survival product `Γ` (manuscript §4.2, line 226) and its
lower bound on good histories.

For a full line `L = lineVertices sc.grid v d` (including the center `v` — distinct from
the punctured `Γ(L; v)` of manuscript line 228), at each Lean step `r` (which
corresponds to manuscript round `r + 1`), we read the pre-sampling state
`s_r = run sc bits r`:
* if `(L ∩ s_r.raw).card = 1`, the step factor is
  `∏ w ∈ candidates sc r s_r ∩ L, (1 - sampling sc r s_r w)`;
* otherwise the step factor is `1`.

`medLineGamma sc L bits t` is the product of these factors over `r < t`. -/

set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false
set_option maxHeartbeats 200000

open GridLineSupports RawNibbleProcess RawNibbleLaw NibbleClockWeights NibbleDirectionSupports
open CertificateScheduleSetup NibbleConcreteInstantiation NibbleConcreteG1G2G3G4Defs
open NibblePlanBounds NibbleGammaEventOne NibbleCertifiedLineLoad NibbleMedDirectionBudget
open NoThreeInLine.Activation Filter
open scoped BigOperators Classical Topology

namespace NibbleMedLineGamma

attribute [local irreducible] CertificateRectangleSchedule.orderedPieces
  CertificateLeafPartition.fullLeaves StaticDensityCertificate.matrix
  CertificateRectangleSchedule.stages NibblePlanBounds.subdividedStages
  NibbleClockWeights.shortDirections

section GenericProduct

/-- Single-step survival factor for a medium-direction line `L` at pre-sampling
state `s` of Lean step `r` (manuscript round `r + 1`). If `L` currently contains
exactly one raw point, it multiplies `(1 - sampling sc r s w)` over all round-`r`
candidates `w` on `L`; otherwise it is `1`. -/
noncomputable def medLineFactor (sc : Schedule) (L : Finset Point) (r : ℕ) (s : State) : ℝ :=
  if (L ∩ s.raw).card = 1 then
    ∏ w ∈ candidates sc r s ∩ L, (1 - sampling sc r s w)
  else 1

/-- Medium-direction line survival product `Γ_t(L)` along sampling history `bits`
over Lean steps `r < t` (manuscript §4.2, line 226). `L` is the full line
including its center, distinct from the punctured `Γ(L; v)` of line 228. -/
noncomputable def medLineGamma (sc : Schedule) (L : Finset Point)
    (bits : ℕ → Point → Bool) (t : ℕ) : ℝ :=
  ∏ r ∈ Finset.range t, medLineFactor sc L r (run sc bits r)

@[simp]
theorem medLineGamma_zero (sc : Schedule) (L : Finset Point) (bits : ℕ → Point → Bool) :
    medLineGamma sc L bits 0 = 1 := by
  simp [medLineGamma]

theorem medLineGamma_succ (sc : Schedule) (L : Finset Point) (bits : ℕ → Point → Bool) (t : ℕ) :
    medLineGamma sc L bits (t + 1) =
      medLineGamma sc L bits t * medLineFactor sc L t (run sc bits t) := by
  simp [medLineGamma, Finset.prod_range_succ]

theorem medLineFactor_nonneg (sc : Schedule) (L : Finset Point) (r : ℕ) (s : State)
    (hinc : 0 ≤ sc.increment r) (hshort : ∀ w, 0 ≤ sc.shortSurvival r w)
    (hlong : ∀ w, 0 ≤ s.longSurvival w) :
    0 ≤ medLineFactor sc L r s := by
  unfold medLineFactor
  split_ifs
  · refine Finset.prod_nonneg fun w _ => sub_nonneg.mpr (sampling_le_one sc r s w)
  · exact zero_le_one

theorem medLineFactor_le_one (sc : Schedule) (L : Finset Point) (r : ℕ) (s : State)
    (hinc : 0 ≤ sc.increment r) (hshort : ∀ w, 0 ≤ sc.shortSurvival r w)
    (hlong : ∀ w, 0 ≤ s.longSurvival w) :
    medLineFactor sc L r s ≤ 1 := by
  unfold medLineFactor
  split_ifs
  · calc
      ∏ w ∈ candidates sc r s ∩ L, (1 - sampling sc r s w)
        ≤ ∏ _w ∈ candidates sc r s ∩ L, (1 : ℝ) :=
          Finset.prod_le_prod₀ (fun w _ => sub_nonneg.mpr (sampling_le_one sc r s w))
            (fun w _ => sub_le_self 1 (sampling_nonneg sc r s w hinc (hshort w) (hlong w)))
      _ = 1 := by simp
  · exact le_rfl

theorem one_sub_medLineFactor_le_sum_sampling (sc : Schedule) (L : Finset Point)
    (r : ℕ) (s : State) (hinc : 0 ≤ sc.increment r)
    (hshort : ∀ w, 0 ≤ sc.shortSurvival r w) (hlong : ∀ w, 0 ≤ s.longSurvival w) :
    1 - medLineFactor sc L r s ≤
      if (L ∩ s.raw).card = 1 then ∑ w ∈ candidates sc r s ∩ L, sampling sc r s w else 0 := by
  unfold medLineFactor
  split_ifs with hcard
  · let p : Point → Set.Icc (0 : ℝ) 1 := fun w =>
      ⟨sampling sc r s w, ⟨sampling_nonneg sc r s w hinc (hshort w) (hlong w),
        sampling_le_one sc r s w⟩⟩
    exact survival_loss_le p (candidates sc r s ∩ L)
  · simp

theorem medLineGamma_nonneg (sc : Schedule) (L : Finset Point)
    (bits : ℕ → Point → Bool) (t : ℕ)
    (hinc : ∀ r, 0 ≤ sc.increment r) (hshort : ∀ r w, 0 ≤ sc.shortSurvival r w) :
    0 ≤ medLineGamma sc L bits t := by
  unfold medLineGamma
  refine Finset.prod_nonneg fun r _ => ?_
  exact medLineFactor_nonneg sc L r (run sc bits r) (hinc r) (hshort r)
    (run_longSurvival_nonneg sc bits r)

theorem medLineGamma_le_one (sc : Schedule) (L : Finset Point)
    (bits : ℕ → Point → Bool) (t : ℕ)
    (hinc : ∀ r, 0 ≤ sc.increment r) (hshort : ∀ r w, 0 ≤ sc.shortSurvival r w) :
    medLineGamma sc L bits t ≤ 1 := by
  unfold medLineGamma
  calc
    ∏ r ∈ Finset.range t, medLineFactor sc L r (run sc bits r)
      ≤ ∏ _r ∈ Finset.range t, (1 : ℝ) :=
        Finset.prod_le_prod₀
          (fun r _ => medLineFactor_nonneg sc L r (run sc bits r) (hinc r) (hshort r)
            (run_longSurvival_nonneg sc bits r))
          (fun r _ => medLineFactor_le_one sc L r (run sc bits r) (hinc r) (hshort r)
            (run_longSurvival_nonneg sc bits r))
    _ = 1 := by simp

/-- `1 - Γ_t(L)` is at most the cumulative capped sampling probability on `L`
over active rounds `r < t` (applying `UniqueLineActivation.survival_loss_le`
at the round level and then at the vertex level). -/
theorem one_sub_medLineGamma_le_sum_sampling (sc : Schedule) (L : Finset Point)
    (bits : ℕ → Point → Bool) (t : ℕ)
    (hinc : ∀ r, 0 ≤ sc.increment r) (hshort : ∀ r w, 0 ≤ sc.shortSurvival r w) :
    1 - medLineGamma sc L bits t ≤
      ∑ r ∈ Finset.range t,
        if (L ∩ (run sc bits r).raw).card = 1 then
          ∑ w ∈ candidates sc r (run sc bits r) ∩ L, sampling sc r (run sc bits r) w
        else 0 := by
  let p : ℕ → Set.Icc (0 : ℝ) 1 := fun r =>
    ⟨1 - medLineFactor sc L r (run sc bits r),
      ⟨sub_nonneg.mpr (medLineFactor_le_one sc L r (run sc bits r) (hinc r) (hshort r)
          (run_longSurvival_nonneg sc bits r)),
       sub_le_self 1 (medLineFactor_nonneg sc L r (run sc bits r) (hinc r) (hshort r)
          (run_longSurvival_nonneg sc bits r))⟩⟩
  have hprod : medLineGamma sc L bits t =
      ∏ r ∈ Finset.range t, (1 - (p r : ℝ)) := by
    unfold medLineGamma
    refine Finset.prod_congr rfl fun r _ => ?_
    simp [p]
  rw [hprod]
  refine (survival_loss_le p (Finset.range t)).trans ?_
  refine Finset.sum_le_sum fun r _ => ?_
  exact one_sub_medLineFactor_le_sum_sampling sc L r (run sc bits r) (hinc r) (hshort r)
    (run_longSurvival_nonneg sc bits r)

end GenericProduct

section CertifiedLowerBound

private theorem subdividedPlan_increment_eq (l : List NibblePlanSubdivision.Stage)
    (c : ℕ) (η : ℝ) (n r : ℕ) :
    (subdividedPlan l c η n).increment r = (subdividedSchedule l c η n).increment r := rfl

private theorem schedule_subdividedPlan_eq (l : List NibblePlanSubdivision.Stage)
    (c : ℕ) (η : ℝ) (n : ℕ) :
    schedule (subdividedPlan l c η n) = subdividedSchedule l c η n := rfl

theorem schedule_certifiedPlan_eq (n : ℕ) :
    schedule (certifiedPlan cutoff0 eta0 n) = certifiedSchedule cutoff0 eta0 n :=
  schedule_subdividedPlan_eq _ cutoff0 eta0 n

theorem certifiedPlan_increment_eq (n r : ℕ) :
    (certifiedPlan cutoff0 eta0 n).increment r =
      (certifiedSchedule cutoff0 eta0 n).increment r :=
  subdividedPlan_increment_eq _ cutoff0 eta0 n r

theorem certifiedSchedule_increment_nonneg_all (n r : ℕ) :
    0 ≤ (certifiedSchedule cutoff0 eta0 n).increment r := by
  rw [certifiedSchedule, NibbleRectanglePlan.rectangleSchedule]
  exact subdividedSchedule_increment_nonneg
    ((CertificateRectangleSchedule.stages CertificateLeafPartition.fullLeaves).map
      (NibbleRectanglePlan.latticeStage n))
    cutoff0 eta0
    (fun s hs => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hs
      exact certifiedStages_density_nonneg u hu) n r

theorem certifiedPlan_increment_nonneg (n r : ℕ) :
    0 ≤ (certifiedPlan cutoff0 eta0 n).increment r := by
  rw [certifiedPlan_increment_eq]
  exact certifiedSchedule_increment_nonneg_all n r

private theorem subdividedSchedule_eq_rectangleSchedule
    (st : List NibbleRectanglePlan.RectangleStage) (c : ℕ) (η : ℝ) (n : ℕ) :
    NibbleRectanglePlan.rectangleSchedule st c η n =
      subdividedSchedule (st.map (NibbleRectanglePlan.latticeStage n)) c η n := rfl

private theorem map_latticeStage_density_sum
    (st : List NibbleRectanglePlan.RectangleStage) (n : ℕ) :
    ((st.map (NibbleRectanglePlan.latticeStage n)).map
      NibblePlanSubdivision.Stage.density).sum =
      (st.map NibbleRectanglePlan.RectangleStage.density).sum := by
  rw [List.map_map]
  congr 1

theorem certifiedSchedule_prefix_increment_le_B0 (n t : ℕ) (hn : 1 ≤ n) :
    (∑ r ∈ Finset.range t, (certifiedSchedule cutoff0 eta0 n).increment r) ≤ B0 := by
  have h := subdividedSchedule_clock_le
    (certifiedStages.map (NibbleRectanglePlan.latticeStage n))
    cutoff0 (η := eta0) n t hn (fun s hs => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
      exact certifiedStages_density_nonneg r hr)
  rw [← subdividedSchedule_eq_rectangleSchedule] at h
  rw [map_latticeStage_density_sum] at h
  exact h

/-- At any round `r` and state `s`, the sum of capped sampling probabilities over
eligible vertices on `L` is at most `sc.increment r * hittingWeight sc r s L`. -/
theorem sum_sampling_eligible_le_increment_mul_hittingWeight (sc : Schedule) (r : ℕ)
    (s : State) (L : Finset Point) :
    (∑ w ∈ candidates sc r s ∩ L, sampling sc r s w) ≤
      sc.increment r * hittingWeight sc r s L := by
  rw [hittingWeight, eligible, Finset.mul_sum]
  refine Finset.sum_le_sum fun w hw => ?_
  have hwC := (Finset.mem_inter.mp hw).1
  simp only [sampling, ite_eq_left hwC, one_div]
  rw [← div_eq_mul_inv]
  exact min_le_right _ _

/-- On any history where the affine `G3` bound holds at steps `0 < r < t` for
`(v, d)`, `1 - Γ_t(L)` is bounded by `(1 + η/100) * load + g3Floor * ∑ increment`.
Lean step `0` contributes `0` unconditionally because `initial.raw = ∅`. -/
theorem one_sub_medLineGamma_le_g3_sum (n t : ℕ) (hn : 1 ≤ n)
    (bits : ℕ → Point → Bool) (v d : Point)
    (hG3_hist : ∀ r, 0 < r → r < t →
      (lineVertices (certifiedPlan cutoff0 eta0 n).grid v d ∩
          (run (certifiedSchedule cutoff0 eta0 n) bits r).raw).card ≤ 1 →
      hittingWeight (certifiedSchedule cutoff0 eta0 n) r
          (run (certifiedSchedule cutoff0 eta0 n) bits r)
          (lineVertices (certifiedPlan cutoff0 eta0 n).grid v d) ≤
        (1 + eta0 / 100) *
            ((lineVertices ((certifiedPlan cutoff0 eta0 n).grid ∩
              (certifiedPlan cutoff0 eta0 n).rectangle r) v d).card : ℝ) /
            (certifiedPlan cutoff0 eta0 n).side +
          (n : ℝ) ^ (-(eta0 / 4))) :
    let sc := certifiedSchedule cutoff0 eta0 n
    let plan := certifiedPlan cutoff0 eta0 n
    let L := lineVertices plan.grid v d
    1 - medLineGamma sc L bits t ≤
      (1 + eta0 / 100) * load plan v d t +
        (n : ℝ) ^ (-(eta0 / 4)) * ∑ r ∈ Finset.range t, sc.increment r := by
  intro sc plan L
  have hinc : ∀ r, 0 ≤ sc.increment r := fun r =>
    subdividedSchedule_increment_nonneg
      (certifiedStages.map (NibbleRectanglePlan.latticeStage n)) cutoff0 eta0
      (fun u hu => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
        exact certifiedStages_density_nonneg x hx) n r
  have hshort : ∀ r w, 0 ≤ sc.shortSurvival r w := fun r w =>
    subdividedSchedule_shortSurvival_nonneg
      (certifiedStages.map (NibbleRectanglePlan.latticeStage n)) cutoff0 eta0 n r w
  refine (one_sub_medLineGamma_le_sum_sampling sc L bits t hinc hshort).trans ?_
  have hstep : ∀ r ∈ Finset.range t,
      (if (L ∩ (run sc bits r).raw).card = 1 then
        ∑ w ∈ candidates sc r (run sc bits r) ∩ L, sampling sc r (run sc bits r) w
      else 0) ≤
      (1 + eta0 / 100) *
          (plan.increment r * ((lineVertices (plan.grid ∩ plan.rectangle r) v d).card : ℝ) /
            plan.side) +
        (n : ℝ) ^ (-(eta0 / 4)) * sc.increment r := by
    intro r hr
    have hrt : r < t := Finset.mem_range.mp hr
    have hplan_inc : plan.increment r = sc.increment r := certifiedPlan_increment_eq n r
    split_ifs with hcard
    · cases r with
      | zero =>
        have hraw0 : (run sc bits 0).raw = ∅ := rfl
        simp [hraw0] at hcard
      | succ k =>
        have hkpos : 0 < k + 1 := Nat.succ_pos k
        have hG3r := hG3_hist (k + 1) hkpos hrt hcard.le
        have hsamp := sum_sampling_eligible_le_increment_mul_hittingWeight
          sc (k + 1) (run sc bits (k + 1)) L
        have hmul := mul_le_mul_of_nonneg_left hG3r (hinc (k + 1))
        refine hsamp.trans (hmul.trans ?_)
        dsimp only [plan]
        rw [← hplan_inc]
        exact le_of_eq (by ring)
    · have hload_nn : 0 ≤ (1 + eta0 / 100) *
          (plan.increment r * ((lineVertices (plan.grid ∩ plan.rectangle r) v d).card : ℝ) /
            plan.side) := by
        have hk : 0 ≤ 1 + eta0 / 100 := by norm_num [eta0]
        have hi : 0 ≤ plan.increment r := hplan_inc ▸ hinc r
        positivity
      have herr_nn : 0 ≤ (n : ℝ) ^ (-(eta0 / 4)) * sc.increment r :=
        mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (hinc r)
      exact add_nonneg hload_nn herr_nn
  calc
    (∑ r ∈ Finset.range t,
      if (L ∩ (run sc bits r).raw).card = 1 then
        ∑ w ∈ candidates sc r (run sc bits r) ∩ L, sampling sc r (run sc bits r) w
      else 0)
      ≤ ∑ r ∈ Finset.range t,
          ((1 + eta0 / 100) *
              (plan.increment r * ((lineVertices (plan.grid ∩ plan.rectangle r) v d).card : ℝ) /
                plan.side) +
            (n : ℝ) ^ (-(eta0 / 4)) * sc.increment r) := Finset.sum_le_sum hstep
    _ = (1 + eta0 / 100) * load plan v d t +
          (n : ℝ) ^ (-(eta0 / 4)) * ∑ r ∈ Finset.range t, sc.increment r := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, load]

/-- **Good-history lower bound for `Γ_t(L)`.**
For all sufficiently large `n`, any round `t`, any history `bits`, and any medium
direction `d` (`cutoff0 < directionSize d ≤ aStar0 n`), if the affine `G3` bound
holds for `(v, d)` on steps `0 < r < t`, then `1 - η²/10⁴ ≤ medLineGamma sc L bits t`. -/
theorem eventually_medLineGamma_lower :
    ∀ᶠ n in atTop,
      let sc := certifiedSchedule cutoff0 eta0 n
      let plan := certifiedPlan cutoff0 eta0 n
      ∀ t (bits : ℕ → Point → Bool) (v d : Point),
        d ∈ (shortDirections (aStar0 n)).filter (fun d => cutoff0 < directionSize d) →
        (∀ r, 0 < r → r < t →
          (lineVertices plan.grid v d ∩ (run sc bits r).raw).card ≤ 1 →
          hittingWeight sc r (run sc bits r) (lineVertices plan.grid v d) ≤
            (1 + eta0 / 100) *
                ((lineVertices (plan.grid ∩ plan.rectangle r) v d).card : ℝ) /
                plan.side +
              (n : ℝ) ^ (-(eta0 / 4))) →
        1 - eta0 ^ 2 / 10 ^ 4 ≤ medLineGamma sc (lineVertices plan.grid v d) bits t := by
  let mainCap : ℝ := (1 + eta0 / 100) * (2 * ((1459 : ℝ) / 500) / (cutoff0 : ℝ))
  let margin : ℝ := eta0 ^ 2 / 10 ^ 4 - mainCap
  have hmargin : 0 < margin := by
    norm_num [margin, mainCap, eta0, cutoff0]
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(eta0 / 4)) * B0) atTop (𝓝 0) := by
    have hrpow : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(eta0 / 4))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num [eta0])).comp tendsto_natCast_atTop_atTop
    simpa only [zero_mul] using hrpow.mul_const B0
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    (hlim.eventually (gt_mem_nhds hmargin)).mono fun _ h => h.le] with n hn herr_le
  intro sc plan t bits v d hd hG3_hist
  obtain ⟨hd_short, hd_gt⟩ := Finset.mem_filter.mp hd
  obtain ⟨hd_le_a, hprim, _⟩ := mem_shortDirections_iff.mp hd_short
  have hd_pos : 0 < directionSize d := lt_of_le_of_lt (Nat.zero_le cutoff0) hd_gt
  have hd_le_n : directionSize d ≤ n := hd_le_a.trans (aStar0_le_side hn)
  have hload : load plan v d t ≤ 2 * ((1459 : ℝ) / 500) / (directionSize d : ℝ) :=
    certifiedPlan_line_load_le cutoff0 eta0 n t v d hprim hd_pos hd_le_n
  have hload_cut : load plan v d t ≤ 2 * ((1459 : ℝ) / 500) / (cutoff0 : ℝ) := by
    refine hload.trans ?_
    have hcut_pos : (0 : ℝ) < (cutoff0 : ℝ) := by norm_num [cutoff0]
    have hcut_le : (cutoff0 : ℝ) ≤ (directionSize d : ℝ) := by exact_mod_cast hd_gt.le
    exact div_le_div_of_nonneg_left (by norm_num) hcut_pos hcut_le
  have hgamma := one_sub_medLineGamma_le_g3_sum n t hn bits v d hG3_hist
  have hclock := certifiedSchedule_prefix_increment_le_B0 n t hn
  have hfloor_nn : 0 ≤ (n : ℝ) ^ (-(eta0 / 4)) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have h1 : (1 + eta0 / 100) * load plan v d t ≤ mainCap :=
    mul_le_mul_of_nonneg_left hload_cut (by norm_num [eta0])
  have h2 : (n : ℝ) ^ (-(eta0 / 4)) * ∑ r ∈ Finset.range t, sc.increment r ≤
      (n : ℝ) ^ (-(eta0 / 4)) * B0 :=
    mul_le_mul_of_nonneg_left hclock hfloor_nn
  have hsub : 1 - medLineGamma sc (lineVertices plan.grid v d) bits t ≤ eta0 ^ 2 / 10 ^ 4 := by
    calc
      1 - medLineGamma sc (lineVertices plan.grid v d) bits t
        ≤ (1 + eta0 / 100) * load plan v d t +
            (n : ℝ) ^ (-(eta0 / 4)) * ∑ r ∈ Finset.range t, sc.increment r := hgamma
      _ ≤ mainCap + (n : ℝ) ^ (-(eta0 / 4)) * B0 := add_le_add h1 h2
      _ ≤ mainCap + margin := add_le_add le_rfl herr_le
      _ = eta0 ^ 2 / 10 ^ 4 := by ring
  linarith

end CertifiedLowerBound

end NibbleMedLineGamma

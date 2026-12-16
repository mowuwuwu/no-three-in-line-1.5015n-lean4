import NibbleG4PredictableStep
import NibbleConcreteG3HarmonicAndPlanClosure

-- `shortDirections cutoff0` 的成员类型会让 linter `constructorNameAsVariable`
-- 在遍历该巨大 Finset 类型时栈溢出；该 linter 与证明内容无关。
-- 不要在此加 `attribute [local irreducible] certifiedPlan`：那会让
-- `certified_increment_nonneg` 的类型与 `makePlan_increment_nonneg` 的结论无法合一。
set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

/-! The actual short-line drift and uniform harmonic constants of the certified plan. -/

open GridLineSupports RawNibbleProcess NibbleClockWeights NibbleDirectionSupports
open RawNibbleLaw NibbleCertifiedLongExposure
open NibbleDirectionIndependence NibblePhiBounds NibbleLongHarmonicObservables
open NibbleG4RoundDrift NibbleG4PredictableStep NibbleRoundDriftProbability
open NibbleGammaSystem NibbleMedDirectionBudget NibbleClockHorizonClosure
open NibbleConcreteG1G2G3G4Defs NibbleCertifiedLineLoad NibbleShortSurvivalClosure
open CertificateRectangleSchedule CertificateLeafPartition
open NibblePlanSubdivision NibbleRectanglePlan
open Bench.Tier1ODE NoThreeInLine.HarmonicLine
open SubPoissonDominance NibbleOverlapFactors NoThreeInLine.Activation
open NibbleConcreteG3HarmonicAndPlanClosure
open NibbleMartingaleAssembly
open scoped BigOperators

namespace NibbleG4CertifiedRoundDrift

-- `shortDirections cutoff0` 是 cutoff0 = 291800000001 规模的 Finset 过滤。
-- 让它在本模块保持不可约，否则 `mem_shortDirections_iff` 的任一方向
-- 都会在具体 cutoff0 上展开并栈溢出（`scratch/tmp_batches/CaseR.lean` 验证）。
attribute [local irreducible] shortDirections

/-- `schedule` only repackages the `Plan` fields. Proving the field lemmas while
it is still reducible and making it irreducible afterwards keeps the 621,753-leaf
`certifiedPlan` from being unfolded during unification. Without this the
`roundProbs_nonneg` call below grew `lean.exe` to 21.9 GB in 300 s. -/
private theorem schedule_increment_nonneg (plan : Plan) (t : ℕ) (h : 0 ≤ plan.increment t) :
    0 ≤ (schedule plan).increment t := h

private theorem schedule_shortSurvival_nonneg (plan : Plan) (t : ℕ) (v : Point)
    (h : 0 ≤ shortWeight plan t v) : 0 ≤ (schedule plan).shortSurvival t v := h

attribute [local irreducible] schedule

/-- Rewrites the cardinality of `shortDirections` along an equality of cutoffs
without reducing `certifiedPlan`. -/
private theorem shortDirections_card_congr {a b : ℕ} (h : a = b) :
    (shortDirections a).card = (shortDirections b).card := by
  subst h; rfl


private theorem certified_increment_nonneg (n t : ℕ) : 0 ≤ (certifiedPlan cutoff0 eta0 n).increment t :=
  makePlan_increment_nonneg n cutoff0 _
    (all_round_densities_nonneg _ _ (latticeStages_density_nonneg _ n (stages_density_nonneg fullLeaves))) t

private theorem UShort_nonneg : 0 ≤ UShort := by
  unfold UShort
  exact mul_nonneg (by norm_num) (Real.log_nonneg ((le_div_iff₀ cShortGap_pos).mpr (by simpa using cShortGap_le_one)))

private theorem cert_clock_mono {n t horizon : ℕ} (hn : cutoff0 ≤ n) (ht : t ≤ horizon)
    (x d : Point) (hsize : directionSize d ≤ cutoff0) (hprim : Int.gcd d.1 d.2 = 1)
    (horient : 0 < d.1 ∨ d = (0, 1)) :
    let plan := certifiedPlan cutoff0 eta0 n
    clock (load plan x d t) ≤ clock (load plan x d horizon) := by
  intro plan
  have h0 := load_nonneg plan x d t (fun j _ => certified_increment_nonneg n j)
  have hGap : load plan x d horizon ≤ 2 - 2 * cShortGap :=
    certifiedPlan_load_le_gap_of_short hn x d hsize hprim horient (t := horizon)
  apply clock_mono h0 _ (hGap.trans_lt (by linarith [cShortGap_pos]))
  unfold load
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ht)
  intro j _ _
  exact div_nonneg (mul_nonneg (certified_increment_nonneg n j) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

noncomputable def shortFactorCap : ℝ := (1 + UShort) * Real.exp UShort

theorem one_add_UShort_le_shortFactorCap : 1 + UShort ≤ shortFactorCap := by
  unfold shortFactorCap
  have h1 : 1 ≤ Real.exp UShort := Real.one_le_exp UShort_nonneg
  have h0 : 0 ≤ 1 + UShort := by linarith [UShort_nonneg]
  calc
    1 + UShort = (1 + UShort) * 1 := (mul_one _).symm
    _ ≤ (1 + UShort) * Real.exp UShort := mul_le_mul_of_nonneg_left h1 h0

theorem one_le_shortFactorCap : 1 ≤ shortFactorCap := by
  exact (le_add_of_nonneg_right UShort_nonneg).trans one_add_UShort_le_shortFactorCap

theorem certified_shortLineHarmonic_range {n t horizon : ℕ} (hn : cutoff0 ≤ n) (ht : t ≤ horizon)
    (x d : Point) (hsize : directionSize d ≤ cutoff0) (hprim : Int.gcd d.1 d.2 = 1)
    (horient : 0 < d.1 ∨ d = (0, 1)) (c : ℕ) :
    shortLineHarmonic (certifiedPlan cutoff0 eta0 n) t horizon x d c ∈ Set.Icc 0 (1 + UShort) := by
  let plan := certifiedPlan cutoff0 eta0 n
  rcases lt_or_ge c 2 with hc | hc
  · have hClock := certifiedPlan_clock_le_U (t := horizon) hn x d hsize hprim horient
    have hU1 : 0 ≤ 1 + UShort := by linarith [UShort_nonneg]
    have h := harmonic_bounds hc (clock_nonneg (load plan x d t))
      (cert_clock_mono hn ht x d hsize hprim horient) hClock
    exact ⟨(inv_nonneg.mpr hU1).trans h.1, h.2⟩
  · have hzero : shortLineHarmonic plan t horizon x d c = 0 :=
      NibbleHarmonicStep.harmonic_of_two_le hc _ _
    rw [hzero]
    constructor <;> linarith [UShort_nonneg]

theorem certified_compensatedShortFactor_range {n t horizon : ℕ} (hn : cutoff0 ≤ n)
    (ht : t + 1 ≤ horizon) (st : State) (x d : Point) (hsize : directionSize d ≤ cutoff0)
    (hprim : Int.gcd d.1 d.2 = 1) (horient : 0 < d.1 ∨ d = (0, 1)) (c : ℕ) :
    compensatedShortFactor (certifiedPlan cutoff0 eta0 n) t horizon st x d c ∈ Set.Icc 0 shortFactorCap := by
  let plan := certifiedPlan cutoff0 eta0 n
  let u := clock (load plan x d t)
  let v := clock (load plan x d (t + 1))
  have hA := certified_shortLineHarmonic_range hn ht x d hsize hprim horient
    ((lineSupport st.raw x d).card + c)
  have hvU : v ≤ UShort := certifiedPlan_clock_le_U (t := t + 1) hn x d hsize hprim horient
  have hu0 : 0 ≤ u := clock_nonneg _
  have hv0 : 0 ≤ v := clock_nonneg _
  have hψ : Real.exp (-UShort) ≤ psi v := by
    calc
      _ ≤ Real.exp (-v) := Real.exp_le_exp.mpr (neg_le_neg hvU)
      _ ≤ psi v := by
        unfold psi
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (show 1 ≤ 1 + v from le_add_of_nonneg_right hv0) (Real.exp_nonneg (-v))
  have hrat0 : 0 ≤ psi u / psi v := div_nonneg (psi_pos hu0).le (psi_pos hv0).le
  have hrat : psi u / psi v ≤ Real.exp UShort := by
    apply (div_le_iff₀ (psi_pos hv0)).mpr
    calc
      _ ≤ 1 := psi_le_one hu0
      _ = Real.exp UShort * Real.exp (-UShort) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      _ ≤ _ := mul_le_mul_of_nonneg_left hψ (Real.exp_nonneg _)
  exact ⟨mul_nonneg hA.1 hrat0, mul_le_mul hA.2 hrat hrat0 (by linarith [UShort_nonneg])⟩

noncomputable def shortLoadStep (plan : Plan) (t : ℕ) (x d : Point) : ℝ :=
  plan.increment t * ((lineVertices (plan.grid ∩ plan.rectangle t) x d).card : ℝ) / plan.side

noncomputable def shortSampleMass (plan : Plan) (t : ℕ) (st : State) (x d : Point) : ℝ :=
  ∑ z ∈ candidateLineSupport plan t st x d, roundProbs (schedule plan) t st z

noncomputable def shortFactorError (plan : Plan) (t : ℕ) (st : State) (x d : Point) (δ : ℝ) : ℝ :=
  let u := clock (load plan x d t)
  let v := clock (load plan x d (t + 1))
  shortFactorCap * (2 * shortSampleMass plan t st x d ^ 2 +
    (2 + (v - u)) * (δ + shortLoadStep plan t x d ^ 2 / cShortGap ^ 3))

theorem certified_compensatedShortFactor_drift_le {n t horizon : ℕ} (hn : cutoff0 ≤ n)
    (ht : t + 1 ≤ horizon) (st : State) (x d : Point) (hsize : directionSize d ≤ cutoff0)
    (hprim : Int.gcd d.1 d.2 = 1) (horient : 0 < d.1 ∨ d = (0, 1))
    (hOpen : OpenFlipWitness.IsOpen (st.raw : Set Point) x) (hlong : ∀ z, 0 ≤ st.longSurvival z)
    (δ : ℝ)
    (hδ : let plan := certifiedPlan cutoff0 eta0 n
      |shortSampleMass plan t st x d - shortLoadStep plan t x d / psi (clock (load plan x d t))| ≤ δ) :
    let plan := certifiedPlan cutoff0 eta0 n
    |(∑ bits, roundLaw (schedule plan) t st bits *
        compensatedShortFactor plan t horizon st x d (shortLineHits plan t st x d bits)) -
      shortLineHarmonic plan t horizon x d ((lineSupport st.raw x d).card)| ≤ shortFactorError plan t st x d δ := by
  intro plan
  let sc := schedule plan
  have hincSc : 0 ≤ sc.increment t := schedule_increment_nonneg plan t (certified_increment_nonneg n t)
  have hshortSc : ∀ z, 0 ≤ sc.shortSurvival t z :=
    fun z => schedule_shortSurvival_nonneg plan t z (shortWeight_pos plan t z).le
  let p (z : sc.grid) : Set.Icc (0 : ℝ) 1 := ⟨roundProbs sc t st z,
    roundProbs_nonneg sc t st hincSc hshortSc hlong z, roundProbs_le_one sc t st z⟩
  have hcount := open_lineSupport_card_lt_two plan st.raw t x hOpen d
    (mem_shortDirections_iff.mpr ⟨hsize, hprim, horient⟩)
  rw [roundLaw_eq_law]
  -- 走抽象的 `short_direction_harmonic_step_abs_error`，把具体事实作为假设传入。
  -- 直接用 `certifiedPlan_short_direction_harmonic_drift` 会让合一展开 621,753 个叶子。
  have hinc : ∀ j < horizon, 0 ≤ plan.increment j := fun j _ => certified_increment_nonneg n j
  have hgap : load plan x d horizon ≤ 2 - 2 * cShortGap :=
    certifiedPlan_load_le_gap_of_short hn x d hsize hprim horient
  have hU : clock (load plan x d horizon) ≤ UShort :=
    certifiedPlan_clock_le_U (t := horizon) hn x d hsize hprim horient
  exact short_direction_harmonic_step_abs_error plan x d t horizon p
    (candidateLineSupport plan t st x d) (lineSupport st.raw x d).card hcount cShortGap_pos ht
    hinc hgap hU hδ

noncomputable def certifiedShortProductError (n t : ℕ) (st : State) (x : Point) (δ : Point → ℝ) : ℝ :=
  let plan := certifiedPlan cutoff0 eta0 n
  shortFactorCap ^ (shortDirections cutoff0).card *
    ∑ d ∈ shortDirections cutoff0, shortFactorError plan t st x d (δ d)

theorem certified_shortProduct_drift_le {n t horizon : ℕ} (hn : cutoff0 ≤ n)
    (ht : t + 1 ≤ horizon) (st : State) (x : Point)
    (hOpen : OpenFlipWitness.IsOpen (st.raw : Set Point) x) (hlong : ∀ z, 0 ≤ st.longSurvival z)
    (δ : Point → ℝ) (hδ : ∀ d ∈ shortDirections cutoff0,
      let plan := certifiedPlan cutoff0 eta0 n
      |shortSampleMass plan t st x d - shortLoadStep plan t x d / psi (clock (load plan x d t))| ≤ δ d) :
    let plan := certifiedPlan cutoff0 eta0 n
    |(∏ d ∈ shortDirections cutoff0, ∑ bits, roundLaw (schedule plan) t st bits *
        compensatedShortFactor plan t horizon st x d (shortLineHits plan t st x d bits)) -
      vertexHarmonic plan st.raw t horizon x| ≤ certifiedShortProductError n t st x δ := by
  intro plan
  let sc := schedule plan
  let p := roundProbs sc t st
  have hincSc : 0 ≤ sc.increment t := schedule_increment_nonneg plan t (certified_increment_nonneg n t)
  have hshortSc : ∀ z, 0 ≤ sc.shortSurvival t z :=
    fun z => schedule_shortSurvival_nonneg plan t z (shortWeight_pos plan t z).le
  have hp0 := roundProbs_nonneg sc t st hincSc hshortSc hlong
  have hp1 := roundProbs_le_one sc t st
  unfold vertexHarmonic phiProduct certifiedShortProductError
  dsimp only
  apply abs_prod_sub_prod_le _ one_le_shortFactorCap
  · intro d hd
    let f (bits : sc.grid → Bool) :=
      compensatedShortFactor plan t horizon st x d (shortLineHits plan t st x d bits)
    obtain ⟨hsize, hprim, horient⟩ := mem_shortDirections_iff.mp hd
    have hf bits := certified_compensatedShortFactor_range hn ht st x d hsize hprim horient
      (shortLineHits plan t st x d bits)
    simp only [roundLaw_eq_law]
    change expect p f ∈ Set.Icc 0 shortFactorCap
    constructor
    · rw [← expect_const p 0]
      exact expect_mono p hp0 hp1 fun bits => (hf bits).1
    · rw [← expect_const p shortFactorCap]
      exact expect_mono p hp0 hp1 fun bits => (hf bits).2
  · intro d hd
    obtain ⟨hsize, hprim, horient⟩ := mem_shortDirections_iff.mp hd
    have h := certified_shortLineHarmonic_range hn (by omega : t ≤ horizon) x d hsize hprim horient
      (lineSupport st.raw x d).card
    exact ⟨h.1, h.2.trans one_add_UShort_le_shortFactorCap⟩
  · intro d hd
    obtain ⟨hsize, hprim, horient⟩ := mem_shortDirections_iff.mp hd
    exact certified_compensatedShortFactor_drift_le hn ht st x d hsize hprim horient hOpen
      hlong (δ d) (hδ d hd)

noncomputable def certifiedVertexCap : ℝ := 2 * shortFactorCap ^ (shortDirections cutoff0).card

noncomputable def certifiedHarmonicLower : ℝ := ((1 + UShort) ^ (shortDirections cutoff0).card)⁻¹

theorem certifiedHarmonicLower_pos : 0 < certifiedHarmonicLower := by
  unfold certifiedHarmonicLower
  exact inv_pos.mpr (pow_pos (by linarith [UShort_nonneg]) _)

theorem longRatio_ge_half_of_mass (plan : Plan) (t : ℕ) (st : State) (x : Point)
    (hinc : 0 ≤ plan.increment t) (hlong : ∀ z, 0 ≤ st.longSurvival z)
    (hMass : (∑ z ∈ liftGrid (schedule plan).grid (longBlockers (schedule plan) t st x),
      roundProbs (schedule plan) t st z) ≤ 1 / 2) : 1 / 2 ≤ longRatio plan t st x := by
  let sc := schedule plan
  have hincSc : 0 ≤ sc.increment t := schedule_increment_nonneg plan t hinc
  have hshortSc : ∀ z, 0 ≤ sc.shortSurvival t z :=
    fun z => schedule_shortSurvival_nonneg plan t z (shortWeight_pos plan t z).le
  let p (z : sc.grid) : Set.Icc (0 : ℝ) 1 := ⟨roundProbs sc t st z,
    roundProbs_nonneg sc t st hincSc hshortSc hlong z, roundProbs_le_one sc t st z⟩
  have h := survival_loss_le p (liftGrid sc.grid (longBlockers sc t st x))
  change 1 - longRatio plan t st x ≤
    ∑ z ∈ liftGrid sc.grid (longBlockers sc t st x), roundProbs sc t st z at h
  linarith only [h, hMass]

theorem certified_vertexProxy_range {n t horizon : ℕ} (hn : cutoff0 ≤ n) (ht : t + 1 ≤ horizon)
    (st : State) (x : Point) (hR : 1 / 2 ≤ longRatio (certifiedPlan cutoff0 eta0 n) t st x)
    (bits : (schedule (certifiedPlan cutoff0 eta0 n)).grid → Bool) :
    vertexProxy (certifiedPlan cutoff0 eta0 n) t horizon st x bits ∈ Set.Icc 0 certifiedVertexCap := by
  let plan := certifiedPlan cutoff0 eta0 n
  have hPos : 0 < longRatio plan t st x := lt_of_lt_of_le (by norm_num) hR
  have hAvoid : avoidLong plan t st x bits ∈ Set.Icc 0 1 := by
    unfold avoidLong
    split <;> constructor <;> norm_num
  have hQuot : avoidLong plan t st x bits / longRatio plan t st x ≤ 2 := by
    apply (div_le_iff₀ hPos).mpr
    linarith only [hAvoid.2, hR]
  have hQuot0 := div_nonneg hAvoid.1 hPos.le
  have hF d (hd : d ∈ shortDirections cutoff0) := by
    obtain ⟨hsize, hprim, horient⟩ := mem_shortDirections_iff.mp hd
    exact certified_compensatedShortFactor_range hn ht st x d hsize hprim horient
      (shortLineHits plan t st x d bits)
  have hProd0 : 0 ≤ ∏ d ∈ shortDirections cutoff0,
      compensatedShortFactor plan t horizon st x d (shortLineHits plan t st x d bits) :=
    Finset.prod_nonneg fun d hd => (hF d hd).1
  have hProd : (∏ d ∈ shortDirections cutoff0,
      compensatedShortFactor plan t horizon st x d (shortLineHits plan t st x d bits)) ≤
      shortFactorCap ^ (shortDirections cutoff0).card := by
    calc
      _ ≤ ∏ _d ∈ shortDirections cutoff0, shortFactorCap :=
        Finset.prod_le_prod₀ (fun d hd => (hF d hd).1) (fun d hd => (hF d hd).2)
      _ = _ := by simp
  exact ⟨mul_nonneg hQuot0 hProd0, mul_le_mul hQuot hProd hProd0 (by norm_num)⟩

theorem certified_vertexHarmonic_bounds {n t horizon : ℕ} (hn : cutoff0 ≤ n) (ht : t ≤ horizon)
    (st : State) (x : Point) (hOpen : OpenFlipWitness.IsOpen (st.raw : Set Point) x) :
    certifiedHarmonicLower ≤ vertexHarmonic (certifiedPlan cutoff0 eta0 n) st.raw t horizon x ∧
      vertexHarmonic (certifiedPlan cutoff0 eta0 n) st.raw t horizon x ≤ certifiedVertexCap := by
  let plan := certifiedPlan cutoff0 eta0 n
  -- 走抽象的 `phiProduct_bounds`，把具体事实作为假设传入。`certifiedPlan_phiProduct_bounds`
  -- 的 `hs` 参数带 `∀ d ∈ shortDirections cutoff0`，应用时会展开该集合。
  have hU0' : 0 ≤ UShort := UShort_nonneg
  have hinc' : ∀ j < horizon, 0 ≤ plan.increment j := fun j _ => certified_increment_nonneg n j
  have hlt2' : ∀ d ∈ shortDirections plan.cutoff, load plan x d horizon < 2 := by
    intro d hd
    obtain ⟨hsize, hprim, horient⟩ := mem_shortDirections_iff.mp hd
    have hgap : load plan x d horizon ≤ 2 - 2 * cShortGap :=
      certifiedPlan_load_le_gap_of_short hn x d hsize hprim horient
    have hc : 0 < 2 * cShortGap := by linarith [cShortGap_pos]
    exact hgap.trans_lt (by linarith)
  have hU' : ∀ d ∈ shortDirections plan.cutoff, clock (load plan x d horizon) ≤ UShort := by
    intro d hd
    obtain ⟨hsize, hprim, horient⟩ := mem_shortDirections_iff.mp hd
    exact certifiedPlan_clock_le_U (t := horizon) hn x d hsize hprim horient
  have hs' : ∀ d ∈ shortDirections plan.cutoff, (lineSupport st.raw x d).card < 2 := by
    intro d hd
    exact open_lineSupport_card_lt_two plan st.raw t x hOpen d hd
  have h := phiProduct_bounds plan t horizon x (fun d => (lineSupport st.raw x d).card)
    hU0' ht hinc' hlt2' hU' hs'
  have hcard : (shortDirections plan.cutoff).card = (shortDirections cutoff0).card :=
    shortDirections_card_congr (rfl : plan.cutoff = cutoff0)
  refine ⟨?_, ?_⟩
  · unfold certifiedHarmonicLower
    rw [← hcard]
    exact h.1
  · unfold certifiedVertexCap
    have h0 : 0 ≤ 1 + UShort := by linarith [UShort_nonneg]
    have h2 : 1 ≤ shortFactorCap := one_le_shortFactorCap
    rw [← hcard]
    have hcap : (1 + UShort) ^ (shortDirections plan.cutoff).card ≤
        shortFactorCap ^ (shortDirections plan.cutoff).card :=
      pow_le_pow_left₀ h0 one_add_UShort_le_shortFactorCap _
    have hnn : 0 ≤ shortFactorCap ^ (shortDirections plan.cutoff).card :=
      pow_nonneg (zero_le_one.trans h2) _
    calc
      _ ≤ (1 + UShort) ^ (shortDirections plan.cutoff).card := h.2
      _ ≤ shortFactorCap ^ (shortDirections plan.cutoff).card := hcap
      _ ≤ 2 * shortFactorCap ^ (shortDirections plan.cutoff).card := by linarith

open scoped Classical in
/-- A uniform bound on the explicit pair costs controls the relative drift of
the actual certified observable, scaled by its value at the round start. -/
theorem certified_twoHorizon_relative_drift_le {n t h₁ h₂ : ℕ} (hn : cutoff0 ≤ n)
    (ht₁ : t + 1 ≤ h₁) (ht₂ : t + 1 ≤ h₂) (A : ℕ) (st : State)
    (center : Point) (i j : ℕ) (δ : Point → Point → ℝ) (μ : ℝ) (hμ : 0 ≤ μ)
    (hlong : ∀ z, 0 < st.longSurvival z)
    (hR : ∀ z, 1 / 2 ≤ longRatio (certifiedPlan cutoff0 eta0 n) t st z)
    (hδ : ∀ z, OpenFlipWitness.IsOpen (st.raw : Set Point) z → ∀ d ∈ shortDirections cutoff0,
      let plan := certifiedPlan cutoff0 eta0 n
      |shortSampleMass plan t st z d - shortLoadStep plan t z d / psi (clock (load plan z d t))| ≤ δ z d)
    (hCost : let plan := certifiedPlan cutoff0 eta0 n
      ∀ d ∈ (shortDirections plan.side).filter (fun d => A < directionSize d),
        ∀ p ∈ roundLinePairs plan center d i j,
          OpenFlipWitness.IsOpen (st.raw : Set Point) p.1 → OpenFlipWitness.IsOpen (st.raw : Set Point) p.2 →
          pairDriftCost plan t st p.1 p.2 certifiedVertexCap
            (certifiedShortProductError n t st p.1 (δ p.1))
            (certifiedShortProductError n t st p.2 (δ p.2)) ≤ μ) :
    let plan := certifiedPlan cutoff0 eta0 n
    |expectationFrom (schedule plan) (fun out => twoHorizonLongWeight plan A (t + 1) h₁ h₂ out center i j)
        1 t st - twoHorizonLongWeight plan A t h₁ h₂ st center i j| ≤
      (μ / certifiedHarmonicLower ^ 2) * twoHorizonLongWeight plan A t h₁ h₂ st center i j := by
  intro plan
  let E (z : Point) := certifiedShortProductError n t st z (δ z)
  let D := (shortDirections plan.side).filter (fun d => A < directionSize d)
  let P := fun d => (roundLinePairs plan center d i j).filter fun p =>
    OpenFlipWitness.IsOpen (st.raw : Set Point) p.1 ∧ OpenFlipWitness.IsOpen (st.raw : Set Point) p.2
  let a := μ / certifiedHarmonicLower ^ 2
  have hside : 0 < plan.side := (show 0 < cutoff0 by norm_num [cutoff0]).trans_le hn
  have hcost := twoHorizon_actual_drift_le plan A t h₁ h₂ st center i j E E hside
    (certified_increment_nonneg n t) hlong (fun z => ne_of_gt ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (hR z)))
    (fun z => certified_vertexProxy_range hn ht₁ st z (hR z))
    (fun z => certified_vertexProxy_range hn ht₂ st z (hR z))
    (fun z hz => let h := certified_vertexHarmonic_bounds hn (by omega : t ≤ h₂) st z hz
      ⟨certifiedHarmonicLower_pos.le.trans h.1, h.2⟩)
    (fun z hz => certified_shortProduct_drift_le hn ht₁ st z hz (fun w => (hlong w).le) (δ z) (hδ z hz))
    (fun z hz => certified_shortProduct_drift_le hn ht₂ st z hz (fun w => (hlong w).le) (δ z) (hδ z hz))
  refine hcost.trans ?_
  change (∑ d ∈ D, ∑ p ∈ P d,
    pairDriftCost plan t st p.1 p.2 certifiedVertexCap (E p.1) (E p.2) / pairDenominator plan t st p.1 p.2) ≤
      a * ∑ d ∈ D, ∑ p ∈ P d, vertexHarmonic plan st.raw t h₁ p.1 * vertexHarmonic plan st.raw t h₂ p.2 /
        pairDenominator plan t st p.1 p.2
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun p hp => ?_
  obtain ⟨hpMem, hx, hy⟩ := Finset.mem_filter.mp hp
  have h₁' := (certified_vertexHarmonic_bounds hn (by omega : t ≤ h₁) st p.1 hx).1
  have h₂' := (certified_vertexHarmonic_bounds hn (by omega : t ≤ h₂) st p.2 hy).1
  have hprod : certifiedHarmonicLower ^ 2 ≤
      vertexHarmonic plan st.raw t h₁ p.1 * vertexHarmonic plan st.raw t h₂ p.2 := by
    rw [pow_two]
    exact mul_le_mul h₁' h₂' certifiedHarmonicLower_pos.le (certifiedHarmonicLower_pos.le.trans h₁')
  have ha : 0 ≤ a := div_nonneg hμ (sq_nonneg _)
  have hEq : a * certifiedHarmonicLower ^ 2 = μ :=
    div_mul_cancel₀ _ (pow_ne_zero _ certifiedHarmonicLower_pos.ne')
  have hB : pairDriftCost plan t st p.1 p.2 certifiedVertexCap (E p.1) (E p.2) ≤
      a * (vertexHarmonic plan st.raw t h₁ p.1 * vertexHarmonic plan st.raw t h₂ p.2) := by
    calc
      _ ≤ μ := hCost d hd p hpMem hx hy
      _ = a * certifiedHarmonicLower ^ 2 := hEq.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hprod ha
  have hden : 0 ≤ pairDenominator plan t st p.1 p.2 := by
    have h1 : 0 ≤ (schedule plan).shortSurvival t p.1 :=
      schedule_shortSurvival_nonneg plan t p.1 (shortWeight_pos plan t p.1).le
    have h2 : 0 ≤ (schedule plan).shortSurvival t p.2 :=
      schedule_shortSurvival_nonneg plan t p.2 (shortWeight_pos plan t p.2).le
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg h1 (hlong p.1).le))
      (mul_nonneg h2 (hlong p.2).le)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hB hden

end NibbleG4CertifiedRoundDrift

import NibbleConcreteEventOneClosure
import NibbleConcreteG2Closure
import NibbleShortSurvivalClosure
import GridCodegreeSum
import DivisorPowerBound
import NibbleMedLineGamma

/-! Geometric calibration and conditional higher-moment bridge for `(G1a)`:

1. Demonstrates why the naive `eventOneChecks` / `eventOneLine` failed when `w ∈ line`
   (`hittingVertices grid w line = grid.erase w`) or `a = b` (`det a a x = 0`), and
   proves that `codedChecks grid grid` + `codedTrace` cover empty, singleton, and
   `≥ 2`-point line traces for every off-line center `w ∈ grid`.
2. Bounds `|(hittingVertices grid w (codedTrace grid a b))|` via
   `PrimitiveLineHitting.grid_secant_card_le` (singleton) and
   `PrimitiveLineHitting.hitting_set_bound` + `DivisorPowerBound.tauSup_le_rpow`
   (`≥ 2` points), giving `≤ n^(1 + eta0/30)` for large `n`, and discharging
   round-0 `hittingWeight ≤ n^(eta0/20)` at `initial`.
3. Bridges `hittingWeight` at step `q` to the open-point inverse-compensator sum of
   `NibbleClosuresG2Conflict.g2_line_tail_le` / `inverse_survival_sum_moment_le`,
   isolating the exact conditional hypotheses (`hcap`, `hinv_le`, `hoverlap`). -/

set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false
set_option maxHeartbeats 400000

open GridLineSupports PrimitiveLineDivisors PrimitiveLineHarmonic PrimitiveLineHitting
open GridCodegreeGrouping GridCodegreeSum DivisorPowerBound
open RawNibbleProcess RawNibbleLaw NibbleClockWeights
open CertificateScheduleSetup NibbleConcreteInstantiation NibbleConcreteG1G2G3G4Defs
open NibbleGammaEventOne NibbleConcreteEventOneClosure NibbleClosuresG2Conflict
open NibbleConcreteG2Closure NibbleMedLineGamma NibbleAsymptoticRates NibbleCertifiedLineLoad
open NibbleShortSurvivalClosure NibblePlanBounds NibbleReachableExpectation
open SubPoissonDominance SubPoissonMomentClosures
open Filter
open scoped BigOperators Classical Topology

namespace NibbleG1aEventOne

private noncomputable abbrev sc₀ (n : ℕ) : Schedule := certifiedSchedule cutoff0 eta0 n

private theorem certifiedSchedule_grid_eq (n : ℕ) :
    (sc₀ n).grid = RawNibbleTarget.grid n := by
  have h : ∀ (st : List NibblePlanSubdivision.Stage) (c : ℕ) (η : ℝ) (m : ℕ),
      (subdividedSchedule st c η m).grid = RawNibbleTarget.grid m := fun _ _ _ _ => rfl
  exact h _ cutoff0 eta0 n

private theorem certifiedSchedule_side_eq (n : ℕ) :
    (sc₀ n).side = n := by
  have h : ∀ (st : List NibblePlanSubdivision.Stage) (c : ℕ) (η : ℝ) (m : ℕ),
      (subdividedSchedule st c η m).side = m := fun _ _ _ _ => rfl
  exact h _ cutoff0 eta0 n

attribute [local irreducible] CertificateScheduleSetup.certifiedSchedule
  NibbleCertifiedLineLoad.certifiedPlan NibbleConcreteInstantiation.certifiedStages
  CertificateRectangleSchedule.orderedPieces CertificateLeafPartition.fullLeaves
  StaticDensityCertificate.matrix CertificateRectangleSchedule.stages
  NibblePlanBounds.subdividedStages NibbleClockWeights.shortDirections

section GeometricCoverage

/-- When the center `w` belongs to `line`, `w` itself witnesses `det w v w = 0`
for every `v ∈ grid.erase w`, collapsing `hittingVertices grid w line` to
`grid.erase w`. -/
theorem hittingVertices_eq_erase_of_mem (grid : Finset Point) {w : Point}
    {line : Finset Point} (hw : w ∈ line) :
    hittingVertices grid w line = grid.erase w := by
  ext v
  simp only [hittingVertices, Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨hvg, hvw, _⟩
    exact ⟨hvw, hvg⟩
  · rintro ⟨hvw, hvg⟩
    refine ⟨hvg, hvw, w, hw, ?_⟩
    unfold det
    ring

theorem det_self_left_eq_zero (a x : Point) : det a a x = 0 := by
  unfold det
  ring

theorem lineTrace_self (grid : Finset Point) (a : Point) :
    lineTrace grid a a = grid := by
  ext x
  simp [lineTrace, det_self_left_eq_zero]

theorem detFromLine_eq_det_pointAt_one (base direction w : Point) :
    detFromLine base direction w = det base (pointAt base direction 1) w := by
  unfold detFromLine det pointAt
  dsimp
  ring

theorem lineVertices_eq_lineTrace_pointAt_one (grid : Finset Point) (base direction : Point) :
    lineVertices grid base direction = lineTrace grid base (pointAt base direction 1) := by
  ext x
  simp only [lineVertices, lineTrace, Finset.mem_filter, detFromLine_eq_det_pointAt_one]

/-- Every nonempty `lineTrace grid o u` (`o ≠ u`) avoiding `w ∈ grid` is matched by
some triple `(w, a, b) ∈ codedChecks grid grid` (with `a = b` for singleton traces
and `a ≠ b` for `≥ 2`-point traces). -/
theorem exists_codedCheck_of_nonempty_lineTrace (grid : Finset Point) {w o u : Point}
    (hw : w ∈ grid) (hou : o ≠ u) (hOff : det o u w ≠ 0)
    (hne : (lineTrace grid o u).Nonempty) :
    ∃ a ∈ grid, ∃ b ∈ grid,
      (w, a, b) ∈ codedChecks grid grid ∧ codedTrace grid a b = lineTrace grid o u := by
  obtain ⟨a, ha, b, hb, heq⟩ := exists_codedTrace_of_nonempty grid hou hne
  refine ⟨a, ha, b, hb, ?_, heq⟩
  unfold codedChecks
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_inter.mpr ⟨hw, hw⟩, Finset.mem_product.mpr ⟨ha, hb⟩⟩, ?_⟩
  change w ∉ codedTrace grid a b
  rw [heq]
  exact fun hmem => hOff (Finset.mem_filter.mp hmem).2

end GeometricCoverage

section HittingSetAndInitialBounds

private theorem inGrid_of_mem_grid {n : ℕ} {p : Point} (hp : p ∈ RawNibbleTarget.grid n) :
    inGrid n p :=
  (RawNibbleTarget.mem_grid_iff n p).mp hp

private theorem hittingVertices_singleton_card_le {n : ℕ} (hn : 1 ≤ n)
    {w a : Point} (hw : w ∈ RawNibbleTarget.grid n) (ha : a ∈ RawNibbleTarget.grid n)
    (hwa : w ≠ a) :
    ((hittingVertices (RawNibbleTarget.grid n) w {a}).card : ℝ) ≤ 2 * (n : ℝ) := by
  have hg : 0 < displacementGCD w a := by
    by_contra h0
    have hgcd : displacementGCD w a = 0 := by omega
    have hx : a.1 - w.1 = 0 := (Int.gcd_eq_zero_iff.mp hgcd).1
    have hy : a.2 - w.2 = 0 := (Int.gcd_eq_zero_iff.mp hgcd).2
    exact hwa (Prod.ext (by linarith) (by linarith))
  have hgrid : ∀ p ∈ hittingVertices (RawNibbleTarget.grid n) w {a}, inGrid n p :=
    fun p hp => inGrid_of_mem_grid (Finset.mem_filter.mp hp).1
  have hline : ∀ p ∈ hittingVertices (RawNibbleTarget.grid n) w {a}, det w a p = 0 := by
    intro p hp
    obtain ⟨_, _, z, hz, hdet⟩ := Finset.mem_filter.mp hp
    rw [Finset.mem_singleton.mp hz] at hdet
    unfold det at hdet ⊢
    linarith
  have hsec := grid_secant_card_le w a (hittingVertices (RawNibbleTarget.grid n) w {a}) n
    (inGrid_of_mem_grid hw) (inGrid_of_mem_grid ha) hg hgrid hline
  have hrecip : reciprocalStep w a ≤ 1 := by
    unfold reciprocalStep
    have hdist_ge : (displacementGCD w a : ℤ) ≤ distance w a := distance_ge_displacementGCD hwa
    have hg_pos : (0 : ℝ) < (displacementGCD w a : ℝ) := by exact_mod_cast hg
    have hd_pos : (0 : ℝ) < (distance w a : ℝ) := by
      have : (0 : ℤ) < distance w a := lt_of_lt_of_le (by exact_mod_cast hg) hdist_ge
      exact_mod_cast this
    rw [div_le_one hd_pos]
    exact_mod_cast hdist_ge
  calc
    ((hittingVertices (RawNibbleTarget.grid n) w {a}).card : ℝ)
      ≤ 2 * (n : ℝ) * reciprocalStep w a := hsec
    _ ≤ 2 * (n : ℝ) * 1 := mul_le_mul_of_nonneg_left hrecip (mul_nonneg (by norm_num) (Nat.cast_nonneg n))
    _ = 2 * (n : ℝ) := mul_one _

private theorem det_pointAt_eq_gcd_mul_detFromLine (a b x : Point) :
    det a (pointAt a (normalizedDirection a b) (displacementGCD a b : ℤ)) x =
      (displacementGCD a b : ℤ) * detFromLine a (normalizedDirection a b) x := by
  unfold det pointAt detFromLine
  dsimp
  ring

private theorem hittingVertices_lineTrace_card_le {n : ℕ} (hn : 1 ≤ n)
    {w a b : Point} (hw : w ∈ RawNibbleTarget.grid n)
    (ha : a ∈ RawNibbleTarget.grid n) (hb : b ∈ RawNibbleTarget.grid n)
    (hab : a ≠ b) (hOff : w ∉ lineTrace (RawNibbleTarget.grid n) a b) :
    ((hittingVertices (RawNibbleTarget.grid n) w (lineTrace (RawNibbleTarget.grid n) a b)).card : ℝ) ≤
      2 * (n : ℝ) * ((tauMax (2 * n * n) : ℝ) * (1 + 4 * (1 + Real.log (n : ℝ)))) := by
  let d := normalizedDirection a b
  obtain ⟨hPrim, hStepPos, hPointAt, _⟩ := normalized_direction_data hab
  have hgPos : 0 < displacementGCD a b := by
    by_contra h0
    have hgcd : displacementGCD a b = 0 := by omega
    have hx : b.1 - a.1 = 0 := (Int.gcd_eq_zero_iff.mp hgcd).1
    have hy : b.2 - a.2 = 0 := (Int.gcd_eq_zero_iff.mp hgcd).2
    exact hab (Prod.ext (by linarith) (by linarith))
  have hgNe : (displacementGCD a b : ℤ) ≠ 0 := by exact_mod_cast hgPos.ne'
  have hDetEquiv : ∀ x, det a b x = 0 ↔ detFromLine a d x = 0 := by
    intro x
    have h1 := det_pointAt_eq_gcd_mul_detFromLine a b x
    change det a (pointAt a d (displacementGCD a b : ℤ)) x =
      (displacementGCD a b : ℤ) * detFromLine a d x at h1
    rw [hPointAt] at h1
    rw [h1, mul_eq_zero]
    simp [hgPos.ne']
  have hOffLine : detFromLine a d w ≠ 0 := by
    intro h0
    apply hOff
    exact Finset.mem_filter.mpr ⟨hw, (hDetEquiv w).mpr h0⟩
  have hStepLe : step d ≤ (n : ℤ) := by
    have hdist : distance a b < (n : ℤ) :=
      grid_distance_lt (inGrid_of_mem_grid ha) (inGrid_of_mem_grid hb)
    have hzero : pointAt a d 0 = a := by ext <;> simp [pointAt]
    have hEq : distance a b = (displacementGCD a b : ℤ) * step d := by
      calc
        distance a b = distance (pointAt a d 0) (pointAt a d (displacementGCD a b : ℤ)) := by
          rw [hzero, hPointAt]
        _ = (displacementGCD a b : ℤ) * step d := by
          rw [distance_pointAt, sub_zero, abs_of_nonneg (Nat.cast_nonneg _)]
    have hg1 : (1 : ℤ) ≤ (displacementGCD a b : ℤ) := by exact_mod_cast hgPos
    nlinarith
  let s : Finset ℤ := (Finset.Ioo (-(n : ℤ)) (n : ℤ)).filter fun k => inGrid n (pointAt a d k)
  have hs_grid : ∀ k ∈ s, inGrid n (pointAt a d k) := fun k hk => (Finset.mem_filter.mp hk).2
  have hsub : hittingVertices (RawNibbleTarget.grid n) w (lineTrace (RawNibbleTarget.grid n) a b) ⊆
      s.biUnion fun k =>
        (RawNibbleTarget.grid n).filter fun x => x ≠ w ∧ det w (pointAt a d k) x = 0 := by
    intro x hx
    obtain ⟨hxG, hxw, z, hzL, hdet⟩ := Finset.mem_filter.mp hx
    obtain ⟨hzG, hzDet⟩ := Finset.mem_filter.mp hzL
    obtain ⟨k, hk⟩ := exists_pointAt_of_det_zero hPrim ((hDetEquiv z).mp hzDet)
    have hzero : pointAt a d 0 = a := by ext <;> simp [pointAt]
    have hdist_az : distance a z < (n : ℤ) :=
      grid_distance_lt (inGrid_of_mem_grid ha) (inGrid_of_mem_grid hzG)
    have hdist_k : distance a z = |k| * step d := by
      calc
        distance a z = distance (pointAt a d 0) (pointAt a d k) := by rw [hzero, hk]
        _ = |k| * step d := by rw [distance_pointAt, sub_zero]
    have hk_abs : |k| < (n : ℤ) := by
      have h1 : (1 : ℤ) ≤ step d := hStepPos
      nlinarith
    have hk_mem : k ∈ s := Finset.mem_filter.mpr
      ⟨Finset.mem_Ioo.mpr (abs_lt.mp hk_abs), hk.symm ▸ inGrid_of_mem_grid hzG⟩
    have hdet' : det w (pointAt a d k) x = 0 := by
      rw [hk]
      unfold det at hdet ⊢
      linarith
    exact Finset.mem_biUnion.mpr
      ⟨k, hk_mem, Finset.mem_filter.mpr ⟨hxG, hxw, hdet'⟩⟩
  have hhit := (show ((hittingVertices (RawNibbleTarget.grid n) w
      (lineTrace (RawNibbleTarget.grid n) a b)).card : ℝ) ≤
      ((s.biUnion fun k => (RawNibbleTarget.grid n).filter fun x =>
        x ≠ w ∧ det w (pointAt a d k) x = 0).card : ℝ) by
      exact_mod_cast Finset.card_le_card hsub).trans
    (hitting_set_bound (RawNibbleTarget.grid n) a d w s n hn
      (inGrid_of_mem_grid hw) (fun p hp => inGrid_of_mem_grid hp) hs_grid hPrim hOffLine hStepPos)
  have hDetLe : (detFromLine a d w).natAbs ≤ 2 * n * n :=
    determinant_natAbs_le a d w n (inGrid_of_mem_grid ha) (inGrid_of_mem_grid hw) hStepLe
  have hTau : ((detFromLine a d w).natAbs.divisors.card : ℝ) ≤ (tauMax (2 * n * n) : ℝ) := by
    exact_mod_cast Finset.le_sup (f := fun m : ℕ => m.divisors.card)
      (Finset.mem_Icc.mpr ⟨Int.natAbs_pos.mpr hOffLine, hDetLe⟩)
  have hstep1 : (1 : ℝ) ≤ (step d : ℝ) := by exact_mod_cast hStepPos
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_nn : 0 ≤ 1 + Real.log (n : ℝ) := by linarith [Real.log_nonneg hn1]
  have hdiv4 : 4 / (step d : ℝ) * (1 + Real.log (n : ℝ)) ≤ 4 * (1 + Real.log (n : ℝ)) := by
    refine mul_le_mul_of_nonneg_right ?_ hlog_nn
    exact div_le_self (by norm_num) hstep1
  refine hhit.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine mul_le_mul hTau (by linarith) (by positivity) (by positivity)

/-- For all sufficiently large `n`, every `j ∈ codedChecks (sc₀ n).grid (sc₀ n).grid`
has hitting set size `≤ n ^ (1 + eta0 / 30)`. -/
theorem eventually_hittingVertices_codedTrace_card_le :
    ∀ᶠ n in atTop, ∀ j ∈ codedChecks (sc₀ n).grid (sc₀ n).grid,
      ((hittingVertices (sc₀ n).grid j.1 (codedTrace (sc₀ n).grid j.2.1 j.2.2)).card : ℝ) ≤
        (n : ℝ) ^ (1 + eta0 / 30) := by
  obtain ⟨Cτ, hCτ_pos, hτ⟩ := tauSup_le_rpow (show 0 < eta0 / 120 by norm_num [eta0])
  have hlog_lim : Tendsto
      (fun n : ℕ => (2 * Cτ * 2 ^ (eta0 / 120)) * ((1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(eta0 / 60))))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(eta0 / 60))) atTop (𝓝 0) :=
      tendsto_natCast_rpow_neg_atTop (by norm_num [eta0])
    have h2 : Tendsto (fun n : ℕ => Real.log (n : ℝ) * (n : ℝ) ^ (-(eta0 / 60))) atTop (𝓝 0) := by
      simpa only [pow_one] using tendsto_log_pow_mul_rpow_neg_atTop 1 (by norm_num [eta0])
    have hsum : Tendsto (fun n : ℕ => (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(eta0 / 60)))
        atTop (𝓝 0) := by
      simpa only [add_mul, one_mul, add_zero] using h1.add h2
    simpa only [mul_zero] using hsum.const_mul (2 * Cτ * 2 ^ (eta0 / 120))
  have hrpow_pos : Tendsto (fun n : ℕ => (n : ℝ) ^ (eta0 / 30)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num [eta0])).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    (hlog_lim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 10 by norm_num))).mono fun _ h => h.le,
    tendsto_atTop.mp hrpow_pos 2] with n hn1 hlog_small hpow2
  intro j hj
  rw [certifiedSchedule_grid_eq n] at hj ⊢
  rcases j with ⟨w, a, b⟩
  have hmem := Finset.mem_filter.mp hj
  have hw : w ∈ RawNibbleTarget.grid n := (Finset.mem_inter.mp (Finset.mem_product.mp hmem.1).1).1
  have ha : a ∈ RawNibbleTarget.grid n := (Finset.mem_product.mp (Finset.mem_product.mp hmem.1).2).1
  have hb : b ∈ RawNibbleTarget.grid n := (Finset.mem_product.mp (Finset.mem_product.mp hmem.1).2).2
  have hOff : w ∉ codedTrace (RawNibbleTarget.grid n) a b := hmem.2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hsplit : (n : ℝ) ^ (1 + eta0 / 30) = (n : ℝ) * (n : ℝ) ^ (eta0 / 30) := by
    rw [Real.rpow_add hn_pos, Real.rpow_one]
  rw [hsplit]
  by_cases hab : a = b
  · rw [codedTrace, ite_eq_left hab] at hOff ⊢
    have hwa : w ≠ a := fun h => hOff (Finset.mem_singleton.mpr h)
    have hsec := hittingVertices_singleton_card_le hn1 hw ha hwa
    calc
      ((hittingVertices (RawNibbleTarget.grid n) w {a}).card : ℝ)
        ≤ 2 * (n : ℝ) := hsec
      _ = (n : ℝ) * 2 := mul_comm _ _
      _ ≤ (n : ℝ) * (n : ℝ) ^ (eta0 / 30) := mul_le_mul_of_nonneg_left hpow2 hn_pos.le
  · rw [codedTrace, ite_eq_right hab] at hOff ⊢
    have hline := hittingVertices_lineTrace_card_le hn1 hw ha hb hab hOff
    have h2nn : 1 ≤ 2 * n * n := by nlinarith
    have hτn : (tauMax (2 * n * n) : ℝ) ≤ Cτ * ((2 * n * n : ℕ) : ℝ) ^ (eta0 / 120) :=
      hτ (2 * n * n) h2nn
    have h2nn_rpow : ((2 * n * n : ℕ) : ℝ) ^ (eta0 / 120) =
        2 ^ (eta0 / 120) * (n : ℝ) ^ (eta0 / 60) := by
      push_cast
      rw [show (2 : ℝ) * n * n = 2 * (n : ℝ) ^ 2 by ring,
        Real.mul_rpow (by norm_num) (by positivity),
        ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul hn_pos.le]
      ring_nf
    have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hlog1 : 1 + 4 * (1 + Real.log (n : ℝ)) ≤ 5 * (1 + Real.log (n : ℝ)) := by
      linarith [Real.log_nonneg hn1R]
    have hcoef_le : 2 * ((tauMax (2 * n * n) : ℝ) * (1 + 4 * (1 + Real.log (n : ℝ)))) ≤
        (n : ℝ) ^ (eta0 / 30) := by
      have hA : 2 * ((tauMax (2 * n * n) : ℝ) * (1 + 4 * (1 + Real.log (n : ℝ)))) ≤
          2 * ((Cτ * (2 ^ (eta0 / 120) * (n : ℝ) ^ (eta0 / 60))) * (5 * (1 + Real.log (n : ℝ)))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        refine mul_le_mul (hτn.trans_eq (by rw [h2nn_rpow])) hlog1 (by positivity) (by positivity)
      have hB : 2 * ((Cτ * (2 ^ (eta0 / 120) * (n : ℝ) ^ (eta0 / 60))) * (5 * (1 + Real.log (n : ℝ)))) =
          5 * ((2 * Cτ * 2 ^ (eta0 / 120)) *
            ((1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(eta0 / 60)))) * (n : ℝ) ^ (eta0 / 30) := by
        have hpow_split : (n : ℝ) ^ (eta0 / 60) =
            (n : ℝ) ^ (-(eta0 / 60)) * (n : ℝ) ^ (eta0 / 30) := by
          rw [← Real.rpow_add hn_pos]
          congr 1
          ring
        rw [hpow_split]
        ring
      have hC : 5 * ((2 * Cτ * 2 ^ (eta0 / 120)) *
          ((1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(eta0 / 60)))) ≤ 1 := by linarith
      calc
        _ ≤ 5 * ((2 * Cτ * 2 ^ (eta0 / 120)) *
              ((1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(eta0 / 60)))) * (n : ℝ) ^ (eta0 / 30) :=
            hA.trans_eq hB
        _ ≤ 1 * (n : ℝ) ^ (eta0 / 30) :=
            mul_le_mul_of_nonneg_right hC (by positivity)
        _ = (n : ℝ) ^ (eta0 / 30) := one_mul _
    calc
      ((hittingVertices (RawNibbleTarget.grid n) w (lineTrace (RawNibbleTarget.grid n) a b)).card : ℝ)
        ≤ (n : ℝ) * (2 * ((tauMax (2 * n * n) : ℝ) * (1 + 4 * (1 + Real.log (n : ℝ))))) := by
          linarith
      _ ≤ (n : ℝ) * (n : ℝ) ^ (eta0 / 30) := mul_le_mul_of_nonneg_left hcoef_le hn_pos.le

/-- At round `0` (`initial`), `compensator = 1` everywhere, so `hittingWeight` on
each `codedChecks` test is at most `card / n ≤ n^(eta0/30) ≤ n^(eta0/20)`. -/
theorem eventually_codedChecks_initial_hittingWeight_le :
    ∀ᶠ n in atTop, ∀ j ∈ codedChecks (sc₀ n).grid (sc₀ n).grid,
      hittingWeight (sc₀ n) 0 initial
        (hittingVertices (sc₀ n).grid j.1 (codedTrace (sc₀ n).grid j.2.1 j.2.2)) ≤
        (n : ℝ) ^ (eta0 / 20) := by
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_hittingVertices_codedTrace_card_le]
    with n hn1 hcard j hj
  let B := hittingVertices (sc₀ n).grid j.1 (codedTrace (sc₀ n).grid j.2.1 j.2.2)
  have hcomp : ∀ w, compensator (sc₀ n) 0 initial w = 1 := by
    intro w
    dsimp only [sc₀]
    rw [← schedule_certifiedPlan_eq n]
    exact NibbleClockWeights.schedule_compensator_initial (certifiedPlan cutoff0 eta0 n) w
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hside : ((sc₀ n).side : ℝ) = (n : ℝ) := by exact_mod_cast certifiedSchedule_side_eq n
  have hsub : eligible (sc₀ n) 0 initial B ⊆ B := Finset.inter_subset_right
  have hhw : hittingWeight (sc₀ n) 0 initial B ≤ (B.card : ℝ) / (n : ℝ) := by
    unfold hittingWeight
    rw [hside]
    calc
      ∑ w ∈ eligible (sc₀ n) 0 initial B, 1 / ((n : ℝ) * compensator (sc₀ n) 0 initial w)
        = ∑ _w ∈ eligible (sc₀ n) 0 initial B, (1 / (n : ℝ)) := by
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [hcomp w, mul_one]
      _ = ((eligible (sc₀ n) 0 initial B).card : ℝ) / (n : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ (B.card : ℝ) / (n : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) hn_pos.le
  have hc1 : (B.card : ℝ) / (n : ℝ) ≤ (n : ℝ) ^ (eta0 / 30) := by
    have hc := hcard j hj
    rw [Real.rpow_add hn_pos, Real.rpow_one] at hc
    exact (div_le_iff₀ hn_pos).mpr (by linarith)
  have hc2 : (n : ℝ) ^ (eta0 / 30) ≤ (n : ℝ) ^ (eta0 / 20) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by norm_num [eta0])
  exact hhw.trans (hc1.trans hc2)

end HittingSetAndInitialBounds

section MomentBridge

theorem hittingWeight_eq_inter_rectangle (sc : Schedule) (q : ℕ) (s : State) (B : Finset Point) :
    hittingWeight sc q s B = hittingWeight sc q s (B ∩ sc.rectangle q) := by
  unfold hittingWeight eligible
  congr 1
  ext x
  simp only [Finset.mem_inter]
  constructor
  · rintro ⟨hxC, hxB⟩
    exact ⟨hxC, hxB, ((mem_candidates_iff sc q s x).mp hxC).2.1⟩
  · rintro ⟨hxC, hxB, _⟩
    exact ⟨hxC, hxB⟩

/-- For any set `B` and state `s` with nonnegative `longSurvival`, the round-`q`
`hittingWeight` is bounded by the open-vertex inverse-compensator sum appearing in
`NibbleClosuresG2Conflict.inverse_survival_sum_moment_le`. -/
theorem hittingWeight_le_open_inverse_sum (sc : Schedule) (q : ℕ) (s : State) (B : Finset Point)
    (hshort : ∀ v, 0 ≤ sc.shortSurvival q v) (hlong : ∀ v, 0 ≤ s.longSurvival v) :
    hittingWeight sc q s B ≤
      ∑ x ∈ B, if OpenFlipWitness.IsOpen (s.raw : Set Point) x then
        1 / ((sc.side : ℝ) * compensator sc q s x) else 0 := by
  unfold hittingWeight eligible
  calc
    ∑ x ∈ candidates sc q s ∩ B, 1 / ((sc.side : ℝ) * compensator sc q s x)
      ≤ ∑ x ∈ B, if OpenFlipWitness.IsOpen (s.raw : Set Point) x then
          1 / ((sc.side : ℝ) * compensator sc q s x) else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => ?_)
        · intro x hx
          obtain ⟨hxC, hxB⟩ := Finset.mem_inter.mp hx
          exact Finset.mem_filter.mpr ⟨hxB, ((mem_candidates_iff sc q s x).mp hxC).2.2⟩
        · exact div_nonneg zero_le_one
            (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hshort x) (hlong x)))

/-- Moment order for `G1a`: `eta0/20 - eta0/30 = eta0/60`, so taking
`k = ⌈20 / (eta0 / 60)⌉` turns the `(n^(eta0/30) / n^(eta0/20))^k` factor into `n^(-20)`. -/
noncomputable def g1aOrder : ℕ := Nat.ceil ((20 : ℝ) / (eta0 / 60))

theorem g1aOrder_mul_slack_ge : (20 : ℝ) ≤ (g1aOrder : ℝ) * (eta0 / 60) := by
  unfold g1aOrder
  exact (div_le_iff₀ (show (0 : ℝ) < eta0 / 60 by norm_num [eta0])).mp (Nat.le_ceil _)

/-- **Conditional single-check higher-moment tail bound for `G1a` (reachable variant).**
Reduces the `hittingWeight > n^(eta0/20)` tail at round `q` to
`NibbleClosuresG2Conflict.g2_line_tail_le_reachable`, restricting both `hcap`
and `hoverlap` to intermediate states `Reachable (sc₀ n) r 0 initial s`. -/
theorem g1a_single_check_tail_conditional_reachable :
    ∃ C0 : ℝ, 0 < C0 ∧
      ∀ᶠ n in atTop, ∀ (q : ℕ) (active : ℕ → State → Prop)
        (j : Point × Point × Point) (hj : j ∈ codedChecks (sc₀ n).grid (sc₀ n).grid)
        (E_bound : ℕ → ℝ) (C_E : ℝ),
        (∀ r s bits, active (r + 1) (transition (sc₀ n) r s bits) → active r s) →
        (∀ r < q, ∀ s, Reachable (sc₀ n) r 0 initial s → active r s →
          ∀ w : (sc₀ n).grid, sampling (sc₀ n) r s w.val ≤ 1 / 2) →
        (∀ out : State, Reachable (sc₀ n) q 0 initial out → active q out →
          ∀ x ∈ hittingVertices (sc₀ n).grid j.1 (codedTrace (sc₀ n).grid j.2.1 j.2.2) ∩
              (sc₀ n).rectangle q,
            OpenFlipWitness.IsOpen (out.raw : Set Point) x →
            1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) q out x) ≤ (n : ℝ) ^ (eta0 / 30)) →
        (∀ U : Finset Point,
          U ⊆ hittingVertices (sc₀ n).grid j.1 (codedTrace (sc₀ n).grid j.2.1 j.2.2) →
          U.card ≤ g1aOrder →
          ∀ r < q, ∀ s, Reachable (sc₀ n) r 0 initial s → active r s →
            roundOverlapCost (sc₀ n) r s ∅ U ≤ E_bound r) →
        (∑ r ∈ Finset.range q, E_bound r) ≤ C_E →
        expectationFrom (sc₀ n) (fun out =>
            if active q out ∧ (n : ℝ) ^ (eta0 / 20) <
                hittingWeight (sc₀ n) q out
                  (hittingVertices (sc₀ n).grid j.1 (codedTrace (sc₀ n).grid j.2.1 j.2.2))
            then (1 : ℝ) else 0) q 0 initial ≤
          ((g1aOrder : ℝ) ^ g1aOrder * (max C0 1) ^ g1aOrder * Real.exp C_E) *
            (n : ℝ) ^ (-20 : ℝ) := by
  obtain ⟨c_short, hc_pos, hc_le1, hShort⟩ := eventually_certifiedSchedule_shortSurvival_lower
  refine ⟨c_short⁻¹, inv_pos.mpr hc_pos, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), certifiedSchedule_setup cutoff0 eta0,
    hShort, eventually_hittingVertices_codedTrace_card_le] with n hn1 hsetup hshort_low hcard
  intro q active j hj E_bound C_E hactive_mono hcap hinv_le hoverlap hE_sum
  obtain ⟨_, _, hinc, hshort_nn⟩ := hsetup
  let B := hittingVertices (sc₀ n).grid j.1 (codedTrace (sc₀ n).grid j.2.1 j.2.2)
  let B_rect := B ∩ (sc₀ n).rectangle q
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hside_eq : (sc₀ n).side = n := certifiedSchedule_side_eq n
  have hside_pos : 0 < (sc₀ n).side := by rw [hside_eq]; omega
  have hshort_pos : ∀ r < q, ∀ v, 0 < (sc₀ n).shortSurvival r v :=
    fun r _ v => lt_of_lt_of_le hc_pos (hshort_low r v)
  have hshort_q : ∀ x ∈ B_rect, 0 < (sc₀ n).shortSurvival q x ∧ (c_short⁻¹)⁻¹ ≤ (sc₀ n).shortSurvival q x := by
    intro x _
    rw [inv_inv]
    exact ⟨lt_of_lt_of_le hc_pos (hshort_low q x), hshort_low q x⟩
  have hthresh : 0 < (n : ℝ) ^ (eta0 / 20) := Real.rpow_pos_of_pos hn_pos _
  have hm_nn : 0 ≤ (n : ℝ) ^ (eta0 / 30) := Real.rpow_nonneg hn_pos.le _
  have htail := g2_line_tail_le_reachable (sc₀ n) q g1aOrder B_rect active c_short⁻¹ ((n : ℝ) ^ (eta0 / 30))
    ((n : ℝ) ^ (eta0 / 20)) E_bound (inv_pos.mpr hc_pos) hm_nn hthresh hside_pos hinc hshort_nn
    hshort_pos hshort_q hactive_mono hcap hinv_le
    (fun U hU hUc r hr s hreach hact =>
      hoverlap U (hU.trans Finset.inter_subset_left) hUc r hr s hreach hact)
  have hcomp_point :
      expectationFrom (sc₀ n) (fun out =>
          if active q out ∧ (n : ℝ) ^ (eta0 / 20) < hittingWeight (sc₀ n) q out B
          then (1 : ℝ) else 0) q 0 initial ≤
        expectationFrom (sc₀ n) (fun out =>
          if active q out ∧ (n : ℝ) ^ (eta0 / 20) ≤ ∑ x ∈ B_rect,
              if OpenFlipWitness.IsOpen (out.raw : Set Point) x then
                1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) q out x) else 0
          then (1 : ℝ) else 0) q 0 initial := by
    apply expectationFrom_le_of_reachable (sc₀ n) _ _ q 0 initial
      (fun r _ _ => hinc r) (fun r _ _ v => hshort_nn r v) (fun _ => zero_le_one)
    intro out hreach
    have hlong := reachable_longSurvival_nonneg (sc₀ n) q 0 initial out hreach (fun _ => zero_le_one)
    have hhw := hittingWeight_le_open_inverse_sum (sc₀ n) q out B_rect (hshort_nn q) hlong
    rw [← hittingWeight_eq_inter_rectangle (sc₀ n) q out B] at hhw
    split_ifs with hl hr
    · exact le_rfl
    · exfalso
      apply hr
      exact ⟨hl.1, hl.2.le.trans hhw⟩
    · exact zero_le_one
    · exact le_rfl
  refine hcomp_point.trans (htail.trans ?_)
  have hB_le : (B_rect.card : ℝ) ≤ (n : ℝ) ^ (1 + eta0 / 30) := by
    have hsub : (B_rect.card : ℝ) ≤ (B.card : ℝ) := by
      exact_mod_cast Finset.card_le_card Finset.inter_subset_left
    exact hsub.trans (hcard j hj)
  have hC0_nn : 0 ≤ c_short⁻¹ := (inv_pos.mpr hc_pos).le
  have hmax_le : max (c_short⁻¹ / ((sc₀ n).side : ℝ) * (B_rect.card : ℝ)) ((n : ℝ) ^ (eta0 / 30)) ≤
      (max c_short⁻¹ 1) * (n : ℝ) ^ (eta0 / 30) := by
    apply max_le
    · rw [show ((sc₀ n).side : ℝ) = (n : ℝ) by exact_mod_cast hside_eq]
      have hdiv_le : c_short⁻¹ / (n : ℝ) * (B_rect.card : ℝ) ≤ c_short⁻¹ * (n : ℝ) ^ (eta0 / 30) := by
        calc
          c_short⁻¹ / (n : ℝ) * (B_rect.card : ℝ)
            ≤ c_short⁻¹ / (n : ℝ) * (n : ℝ) ^ (1 + eta0 / 30) :=
              mul_le_mul_of_nonneg_left hB_le (div_nonneg hC0_nn hn_pos.le)
          _ = c_short⁻¹ * (n : ℝ) ^ (eta0 / 30) := by
              rw [Real.rpow_add hn_pos, Real.rpow_one]
              field_simp [hn_pos.ne']
      exact hdiv_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hm_nn)
    · exact le_mul_of_one_le_left hm_nn (le_max_right _ _)
  have hmax_nn : 0 ≤ max (c_short⁻¹ / ((sc₀ n).side : ℝ) * (B_rect.card : ℝ)) ((n : ℝ) ^ (eta0 / 30)) :=
    le_max_of_le_right hm_nn
  have hpow_le : (max (c_short⁻¹ / ((sc₀ n).side : ℝ) * (B_rect.card : ℝ)) ((n : ℝ) ^ (eta0 / 30))) ^ g1aOrder /
      ((n : ℝ) ^ (eta0 / 20)) ^ g1aOrder ≤
      (max c_short⁻¹ 1) ^ g1aOrder * (n : ℝ) ^ (-20 : ℝ) := by
    calc
      _ ≤ ((max c_short⁻¹ 1 * (n : ℝ) ^ (eta0 / 30)) ^ g1aOrder) /
            ((n : ℝ) ^ (eta0 / 20)) ^ g1aOrder :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ hmax_nn hmax_le g1aOrder) (by positivity)
      _ = (max c_short⁻¹ 1) ^ g1aOrder *
            ((n : ℝ) ^ (eta0 / 30) / (n : ℝ) ^ (eta0 / 20)) ^ g1aOrder := by
          rw [mul_pow, div_pow, mul_div_assoc]
      _ = (max c_short⁻¹ 1) ^ g1aOrder * (n : ℝ) ^ (-((g1aOrder : ℝ) * (eta0 / 60))) := by
          congr 1
          have hsub : (n : ℝ) ^ (eta0 / 30) / (n : ℝ) ^ (eta0 / 20) = (n : ℝ) ^ (-(eta0 / 60)) := by
            rw [← Real.rpow_sub hn_pos]
            congr 1
            ring
          rw [hsub, ← Real.rpow_natCast ((n : ℝ) ^ (-(eta0 / 60))) g1aOrder,
            ← Real.rpow_mul hn_pos.le]
          congr 1
          ring
      _ ≤ (max c_short⁻¹ 1) ^ g1aOrder * (n : ℝ) ^ (-20 : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1)
            (neg_le_neg g1aOrder_mul_slack_ge)
  have hE_le : Real.exp (∑ j ∈ Finset.range q, E_bound j) ≤ Real.exp C_E :=
    Real.exp_le_exp.mpr hE_sum
  calc
    (g1aOrder : ℝ) ^ g1aOrder *
        (max (c_short⁻¹ / ((sc₀ n).side : ℝ) * (B_rect.card : ℝ)) ((n : ℝ) ^ (eta0 / 30))) ^ g1aOrder *
        Real.exp (∑ j ∈ Finset.range q, E_bound j) / ((n : ℝ) ^ (eta0 / 20)) ^ g1aOrder
      = (g1aOrder : ℝ) ^ g1aOrder *
          ((max (c_short⁻¹ / ((sc₀ n).side : ℝ) * (B_rect.card : ℝ)) ((n : ℝ) ^ (eta0 / 30))) ^ g1aOrder /
            ((n : ℝ) ^ (eta0 / 20)) ^ g1aOrder) *
          Real.exp (∑ j ∈ Finset.range q, E_bound j) := by ring
    _ ≤ (g1aOrder : ℝ) ^ g1aOrder * ((max c_short⁻¹ 1) ^ g1aOrder * (n : ℝ) ^ (-20 : ℝ)) *
          Real.exp C_E :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (by positivity)) hE_le
          (Real.exp_nonneg _) (by positivity)
    _ = ((g1aOrder : ℝ) ^ g1aOrder * (max c_short⁻¹ 1) ^ g1aOrder * Real.exp C_E) *
          (n : ℝ) ^ (-20 : ℝ) := by ring

/-- **Conditional single-check higher-moment tail bound for `G1a`.** -/
theorem g1a_single_check_tail_conditional :
    ∃ C0 : ℝ, 0 < C0 ∧
      ∀ᶠ n in atTop, ∀ (q : ℕ) (active : ℕ → State → Prop)
        (j : Point × Point × Point) (hj : j ∈ codedChecks (sc₀ n).grid (sc₀ n).grid)
        (E_bound : ℕ → ℝ) (C_E : ℝ),
        (∀ r s bits, active (r + 1) (transition (sc₀ n) r s bits) → active r s) →
        (∀ r < q, ∀ s, active r s → ∀ w : (sc₀ n).grid, sampling (sc₀ n) r s w.val ≤ 1 / 2) →
        (∀ out : State, Reachable (sc₀ n) q 0 initial out → active q out →
          ∀ x ∈ hittingVertices (sc₀ n).grid j.1 (codedTrace (sc₀ n).grid j.2.1 j.2.2),
            OpenFlipWitness.IsOpen (out.raw : Set Point) x →
            1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) q out x) ≤ (n : ℝ) ^ (eta0 / 30)) →
        (∀ U : Finset Point,
          U ⊆ hittingVertices (sc₀ n).grid j.1 (codedTrace (sc₀ n).grid j.2.1 j.2.2) →
          U.card ≤ g1aOrder →
          ∀ r < q, ∀ s, active r s → roundOverlapCost (sc₀ n) r s ∅ U ≤ E_bound r) →
        (∑ r ∈ Finset.range q, E_bound r) ≤ C_E →
        expectationFrom (sc₀ n) (fun out =>
            if active q out ∧ (n : ℝ) ^ (eta0 / 20) <
                hittingWeight (sc₀ n) q out
                  (hittingVertices (sc₀ n).grid j.1 (codedTrace (sc₀ n).grid j.2.1 j.2.2))
            then (1 : ℝ) else 0) q 0 initial ≤
          ((g1aOrder : ℝ) ^ g1aOrder * (max C0 1) ^ g1aOrder * Real.exp C_E) *
            (n : ℝ) ^ (-20 : ℝ) := by
  obtain ⟨C0, hC0, htail⟩ := g1a_single_check_tail_conditional_reachable
  refine ⟨C0, hC0, ?_⟩
  filter_upwards [htail] with n hmain
  intro q active j hj E_bound C_E hactive_mono hcap hinv_le hoverlap hE_sum
  exact hmain q active j hj E_bound C_E hactive_mono
    (fun r hr s _ hact => hcap r hr s hact)
    (fun out hr hact x hx hopen => hinv_le out hr hact x (Finset.mem_inter.mp hx).1 hopen)
    (fun U hU hUc r hr s _ hact => hoverlap U hU hUc r hr s hact)
    hE_sum

end MomentBridge

end NibbleG1aEventOne

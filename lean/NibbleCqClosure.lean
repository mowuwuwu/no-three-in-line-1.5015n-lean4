import NibbleCertifiedActiveCountClosure

/-! Unconditional closure of `Comp.cq`, the manuscript's cumulative unweighted
hit count `C_q(w, L) = |H(w, L) ∩ W_{≤ q}| ≤ n^(η/10)` (manuscript §4.2, `:299`).

The proof follows Proposition 4.2 Step 1 of the manuscript: apply
`SubPoissonMomentClosures.raw_set_tail_le` to `B := hittingVertices grid j.1
(codedTrace grid j.2.1 j.2.2)` with `active := goodBefore (sc₀ n) (P n) (t + 1)`.
That `active` never reads the target round's `G2`/`G4`, so the resulting bound is
unconditional. The `hoverlap` input is supplied by
`NibbleCertifiedActiveCountClosure.certified_general_hoverlap_explicit cqOrder`,
and `|B| ≤ n^(1 + η/30)` by
`NibbleG1aEventOne.eventually_hittingVertices_codedTrace_card_le`.

**Order calibration.** `raw_set_tail_le` gives the tail `((k + μ) / threshold)^k`
with `threshold = n^(η/10)` and
`μ = p_rate · |B|`, `p_rate = C0 · (Σ increment) / side ≤ C0 · B0 / n`.
With `|B| ≤ n^(1 + η/30)` this is `μ ≤ C0 · B0 · n^(η/30)`. So
`(k + μ) / threshold ≤ C' · n^(η/30 − η/10) = C' · n^(−η/15)`, and taking
`k = ⌈20 / (η/15)⌉₊` makes the `k`-th power `≤ (C')^k · n^(−20)`. The constant
`(C')^k` is absorbed by `∀ᶠ n` because `n^(η/30) → ∞`. -/

set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false
set_option maxHeartbeats 1200000

open GridLineSupports RawNibbleProcess RawNibbleLaw NibbleClockWeights NibbleDirectionSupports
open CertificateScheduleSetup NibbleConcreteInstantiation NibbleConcreteG1G2G3G4Defs
open CertificateLeafPartition CertificateRectangleSchedule NibblePlanBounds
open NibbleGammaEventOne NibbleMedInputs NibbleClosuresG2Conflict
open NibbleCertifiedLongExposure NibbleCertifiedLineLoad
open NibbleConcreteEventOneClosure NibbleConcreteG2Closure
open NibbleG4FirstFailure NibbleFirstFailureUnion
open NibbleAggregateClosure NibbleAggregatePlanClosure NibbleReachableExpectation
open NibbleAsymptoticRates NibbleReplayHistory NibbleMedLineGamma NibbleG1aEventOne
open NibbleCertifiedG4MedClosure NibbleG1G2OverlapClosure NibbleYovG2LineClosure
open NibbleLongHarmonicObservables NibbleClockHorizonClosure NibbleShortSurvivalClosure
open PrimitiveLineDivisors SubPoissonDominance SubPoissonMomentClosures Filter
open NibbleCertifiedActiveCountClosure
open scoped BigOperators Classical Topology

namespace NibbleCqClosure

private noncomputable abbrev sc₀ (n : ℕ) : Schedule := certifiedSchedule cutoff0 eta0 n

private noncomputable abbrev R₀ (n : ℕ) : ℕ := certifiedRounds eta0 n

attribute [local irreducible] certifiedSchedule
attribute [local irreducible] orderedPieces fullLeaves StaticDensityCertificate.matrix
attribute [local irreducible] stages subdividedStages shortDirections
attribute [local irreducible] certifiedPlan certifiedStages

/-! ### The moment order -/

/-- The moment order of the `Comp.cq` tail bound: `⌈20 / (η/15)⌉₊`. -/
noncomputable def cqOrder : ℕ := Nat.ceil ((20 : ℝ) / (eta0 / 15))

theorem cqOrder_pos : 0 < cqOrder := by
  unfold cqOrder
  exact Nat.ceil_pos.mpr (by norm_num [eta0])

theorem cqOrder_mul_slack_ge : 20 ≤ (cqOrder : ℝ) * (eta0 / 15) := by
  unfold cqOrder
  have hpos : (0 : ℝ) < eta0 / 15 := by norm_num [eta0]
  have h := Nat.le_ceil ((20 : ℝ) / (eta0 / 15))
  have hmul := mul_le_mul_of_nonneg_right h hpos.le
  have h1 : (20 : ℝ) / (eta0 / 15) * (eta0 / 15) = 20 := div_mul_cancel₀ 20 hpos.ne'
  linarith

theorem certifiedHoverlapCap_cqOrder_nonneg : 0 ≤ certifiedHoverlapCap cqOrder :=
  certifiedHoverlapCap_nonneg cqOrder

/-! ### The single-check tail bound -/

private theorem sc₀_grid_eq (n : ℕ) : (sc₀ n).grid = RawNibbleTarget.grid n := by
  have h : ∀ (st : List NibblePlanSubdivision.Stage) (c : ℕ) (η : ℝ) (m : ℕ),
      (subdividedSchedule st c η m).grid = RawNibbleTarget.grid m := fun _ _ _ _ => rfl
  dsimp only [sc₀]
  rw [certifiedSchedule, NibbleRectanglePlan.rectangleSchedule]
  exact h _ cutoff0 eta0 n

/-- `hittingVertices grid j.1 (codedTrace …)` always lies in `grid`, hence in
`RawNibbleTarget.grid n`. -/
private theorem hittingVertices_codedTrace_subset_grid {n : ℕ}
    (j : Point × Point × Point) :
    hittingVertices (sc₀ n).grid j.1 (codedTrace (sc₀ n).grid j.2.1 j.2.2) ⊆
      RawNibbleTarget.grid n := by
  intro x hx
  have hxG : x ∈ (sc₀ n).grid := (Finset.mem_filter.mp hx).1
  rwa [sc₀_grid_eq n] at hxG

/-- **Single-check conditional higher-moment tail bound for `Comp.cq`.**

For every `j ∈ codedChecks (sc₀ n).grid (sc₀ n).grid` the event
`n^(η/10) < |H(j) ∩ out.raw|` has `goodBefore`-stopped expectation at most
`C · n^(-20)` for a constant `C`. Only `goodBefore` is required: no target-round
`G2`/`G4` is used, so the bound is unconditional. -/
theorem cq_single_check_tail_conditional :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ n in atTop, ∀ t < R₀ n,
        ∀ j ∈ codedChecks (sc₀ n).grid (sc₀ n).grid,
          expectationFrom (sc₀ n) (fun out =>
              if goodBefore (sc₀ n) (P n) (t + 1) (t + 1) out ∧
                  (n : ℝ) ^ (eta0 / 10) <
                    ((hittingVertices (sc₀ n).grid j.1
                        (codedTrace (sc₀ n).grid j.2.1 j.2.2) ∩ out.raw).card : ℝ)
              then (1 : ℝ) else 0) (t + 1) 0 initial ≤
            C * (n : ℝ) ^ (-20 : ℝ) := by
  obtain ⟨c_short, hc_pos, _, hShort⟩ := eventually_certifiedSchedule_shortSurvival_lower
  have hov := certified_general_hoverlap_explicit cqOrder
  -- The constant `K ^ cqOrder` is absorbed by `∀ᶠ n` through `n^(η/30) → ∞`.
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (eta0 / 30)) atTop atTop := by
    refine (tendsto_rpow_atTop (by norm_num [eta0])).comp tendsto_natCast_atTop_atTop
  let K : ℝ := 1 + c_short⁻¹ * B0
  have hK_pos : 0 < K := by
    have : 0 ≤ c_short⁻¹ * B0 := mul_nonneg (inv_nonneg.mpr hc_pos.le) B0_nonneg
    linarith
  have hKpow_pos : 0 < K ^ cqOrder := pow_pos hK_pos _
  -- `n^(eta0/30) ≥ max (K ^ cqOrder) (cqOrder + 1)` eventually.
  have hbig : ∀ᶠ (n : ℕ) in atTop,
      K ^ cqOrder ≤ (n : ℝ) ^ (eta0 / 30) ∧ (cqOrder : ℝ) + 1 ≤ (n : ℝ) ^ (eta0 / 30) :=
    (tendsto_atTop.mp hlim (K ^ cqOrder)).and (tendsto_atTop.mp hlim ((cqOrder : ℝ) + 1))
  refine ⟨K ^ cqOrder * Real.exp (certifiedHoverlapCap cqOrder),
    mul_nonneg hKpow_pos.le (Real.exp_nonneg _), ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), certifiedSchedule_setup cutoff0 eta0,
    hShort, hov, sampling_le_half_of_reachable_goodBefore,
    eventually_hittingVertices_codedTrace_card_le, hbig] with
    n hn1 hsetup hshort_low hOV hcap_good hcard hbig_n
  obtain ⟨hside_eq, _, hinc_sc, hshort_sc⟩ := hsetup
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  intro t ht j hj
  obtain ⟨E_bound, hE_sum, hE_ov⟩ := hOV t ht
  let B := hittingVertices (sc₀ n).grid j.1 (codedTrace (sc₀ n).grid j.2.1 j.2.2)
  let active : ℕ → State → Prop := fun r s => goodBefore (sc₀ n) (P n) (t + 1) r s
  have hactive_mono : ∀ r s bits, active (r + 1) (transition (sc₀ n) r s bits) → active r s :=
    fun r s bits h => goodBefore_mono (sc₀ n) (P n) (t + 1) r s bits h
  have hcap : ∀ r < t + 1, ∀ s, Reachable (sc₀ n) r 0 initial s → active r s →
      ∀ w : (sc₀ n).grid, sampling (sc₀ n) r s w.val ≤ 1 / 2 := fun r hr s hreach hact w =>
    hcap_good (t + 1) r s hr hreach hact w
  have hshort_pos : ∀ r < t + 1, ∀ v, 0 < (sc₀ n).shortSurvival r v :=
    fun r _ v => lt_of_lt_of_le hc_pos (hshort_low r v)
  have hshortCap : ∀ r < t + 1, ∀ u ∈ B, (c_short⁻¹)⁻¹ ≤ (sc₀ n).shortSurvival r u := by
    intro r _ u _
    rw [inv_inv]
    exact hshort_low r u
  have hB_grid : B ⊆ RawNibbleTarget.grid n := hittingVertices_codedTrace_subset_grid j
  have hcardB : (B.card : ℝ) ≤ (n : ℝ) ^ (1 + eta0 / 30) := hcard j hj
  have hcardB_nat : B.card ≤ (n : ℝ) ^ (1 + eta0 / 30) := by exact_mod_cast hcardB
  have hoverlap : ∀ (T : Finset Point), T ⊆ B → T.card ≤ cqOrder → ∀ roundOf : Point → ℕ,
      (∀ u ∈ T, roundOf u < t + 1) → ∀ r < t + 1, ∀ s, Reachable (sc₀ n) r 0 initial s →
        active r s →
        roundOverlapCost (sc₀ n) r s (takeAt T roundOf r) (openAt T ∅ roundOf (r + 1)) ≤
          E_bound r := by
    intro T hT hT_card roundOf _ r hr s hreach hact
    have htake_sub : takeAt T roundOf r ⊆ T :=
      fun x hx => (Finset.mem_filter.mp hx).1
    have hopen_sub : openAt T ∅ roundOf (r + 1) ⊆ T := by
      intro x hx
      simp only [openAt, takeAfter, Finset.mem_union, Finset.mem_filter,
        Finset.notMem_empty, or_false] at hx
      exact hx.1
    exact hE_ov (takeAt T roundOf r) (openAt T ∅ roundOf (r + 1))
      (htake_sub.trans (hT.trans hB_grid)) (hopen_sub.trans (hT.trans hB_grid))
      ((Finset.card_le_card htake_sub).trans hT_card)
      ((Finset.card_le_card hopen_sub).trans hT_card) r hr s hreach hact
  have hthresh : 0 < (n : ℝ) ^ (eta0 / 10) := Real.rpow_pos_of_pos (by exact_mod_cast hn_pos) _
  have hside_pos : 0 < (sc₀ n).side := by rw [hside_eq]; omega
  have hraw := raw_set_tail_le (sc₀ n) (t + 1) B active c_short⁻¹ E_bound
    (inv_pos.mpr hc_pos) hside_pos
    (fun r _ => hinc_sc r) (fun r hr => hshort_pos r hr) hshortCap
    hactive_mono hcap cqOrder hoverlap hthresh
  -- Bound `((k + μ) / threshold)^k`.
  have hsum_inc : (∑ r ∈ Finset.range (t + 1), (sc₀ n).increment r) ≤ B0 :=
    certifiedSchedule_prefix_increment_le_B0 n (t + 1) hn1
  have hp_rate : c_short⁻¹ * (∑ r ∈ Finset.range (t + 1), (sc₀ n).increment r) / (sc₀ n).side ≤
      c_short⁻¹ * B0 / (n : ℝ) := by
    rw [hside_eq]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsum_inc (inv_nonneg.mpr hc_pos.le))
      (Nat.cast_nonneg n)
  have hμ : c_short⁻¹ * (∑ r ∈ Finset.range (t + 1), (sc₀ n).increment r) / (sc₀ n).side *
      (B.card : ℝ) ≤ c_short⁻¹ * B0 * (n : ℝ) ^ (eta0 / 30) := by
    calc
      _ ≤ (c_short⁻¹ * B0 / (n : ℝ)) * (n : ℝ) ^ (1 + eta0 / 30) :=
        mul_le_mul hp_rate hcardB (Nat.cast_nonneg _) (div_nonneg
          (mul_nonneg (inv_nonneg.mpr hc_pos.le) B0_nonneg) (Nat.cast_nonneg n))
      _ = c_short⁻¹ * B0 * ((n : ℝ) ^ (1 + eta0 / 30) / (n : ℝ)) := by ring
      _ = c_short⁻¹ * B0 * (n : ℝ) ^ (eta0 / 30) := by
        congr 1
        rw [Real.rpow_add (by exact_mod_cast hn_pos), Real.rpow_one, mul_div_cancel_left₀ _
          (by exact_mod_cast hn_pos.ne')]
  have hnum : (cqOrder : ℝ) +
      c_short⁻¹ * (∑ r ∈ Finset.range (t + 1), (sc₀ n).increment r) / (sc₀ n).side *
        (B.card : ℝ) ≤ K * (n : ℝ) ^ (eta0 / 30) := by
    have hc1 : (cqOrder : ℝ) ≤ (n : ℝ) ^ (eta0 / 30) := by linarith [hbig_n.2]
    have hc2 : 0 ≤ c_short⁻¹ * B0 := mul_nonneg (inv_nonneg.mpr hc_pos.le) B0_nonneg
    dsimp only [K]
    linarith [hμ, hc1, hc2]
  have hk_le : ((cqOrder : ℝ) +
      c_short⁻¹ * (∑ r ∈ Finset.range (t + 1), (sc₀ n).increment r) / (sc₀ n).side *
        (B.card : ℝ)) / (n : ℝ) ^ (eta0 / 10) ≤ K * (n : ℝ) ^ (-(eta0 / 15)) := by
    calc
      _ ≤ K * (n : ℝ) ^ (eta0 / 30) / (n : ℝ) ^ (eta0 / 10) :=
        div_le_div_of_nonneg_right hnum (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      _ = K * ((n : ℝ) ^ (eta0 / 30) / (n : ℝ) ^ (eta0 / 10)) := by ring
      _ = K * (n : ℝ) ^ (-(eta0 / 15)) := by
        congr 1
        rw [← Real.rpow_sub (by exact_mod_cast hn_pos)]
        congr 1
        norm_num [eta0]
  have hpow : (((cqOrder : ℝ) +
      c_short⁻¹ * (∑ r ∈ Finset.range (t + 1), (sc₀ n).increment r) / (sc₀ n).side *
        (B.card : ℝ)) / (n : ℝ) ^ (eta0 / 10)) ^ cqOrder ≤
      K ^ cqOrder * (n : ℝ) ^ (-20 : ℝ) := by
    have hsum_nn : 0 ≤ ∑ r ∈ Finset.range (t + 1), (sc₀ n).increment r :=
      Finset.sum_nonneg fun r _ => hinc_sc r
    have hside_nn : 0 < ((sc₀ n).side : ℝ) := by exact_mod_cast hside_pos
    have hbase_nn : 0 ≤ ((cqOrder : ℝ) +
        c_short⁻¹ * (∑ r ∈ Finset.range (t + 1), (sc₀ n).increment r) / (sc₀ n).side *
          (B.card : ℝ)) / (n : ℝ) ^ (eta0 / 10) :=
      div_nonneg
        (add_nonneg (Nat.cast_nonneg _)
          (mul_nonneg (div_nonneg (mul_nonneg (inv_nonneg.mpr hc_pos.le) hsum_nn) hside_nn.le)
            (Nat.cast_nonneg _)))
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    calc
      _ ≤ (K * (n : ℝ) ^ (-(eta0 / 15))) ^ cqOrder :=
        pow_le_pow_left₀ hbase_nn hk_le cqOrder
      _ = K ^ cqOrder * ((n : ℝ) ^ (-(eta0 / 15))) ^ cqOrder := mul_pow _ _ _
      _ = K ^ cqOrder * (n : ℝ) ^ ((cqOrder : ℝ) * (-(eta0 / 15))) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ (-(eta0 / 15))) cqOrder,
          ← Real.rpow_mul (Nat.cast_nonneg n), mul_comm (-(eta0 / 15)) (cqOrder : ℝ)]
      _ ≤ K ^ cqOrder * (n : ℝ) ^ (-20 : ℝ) := by
        have hexp : (cqOrder : ℝ) * (-(eta0 / 15)) ≤ -20 := by
          have h := cqOrder_mul_slack_ge
          linarith
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hnR hexp) hKpow_pos.le
  have hle :
      expectationFrom (sc₀ n) (fun out =>
          if active (t + 1) out ∧ (n : ℝ) ^ (eta0 / 10) < ((B ∩ out.raw).card : ℝ)
          then (1 : ℝ) else 0) (t + 1) 0 initial ≤
        expectationFrom (sc₀ n) (fun out =>
          if active (t + 1) out ∧ (n : ℝ) ^ (eta0 / 10) ≤ ((out.raw ∩ B).card : ℝ)
          then (1 : ℝ) else 0) (t + 1) 0 initial := by
    apply expectationFrom_le_of_le (sc₀ n) _ _ (t + 1) 0 initial
      (fun r _ _ => hinc_sc r) (fun r _ _ v => hshort_sc r v) (fun _ => zero_le_one)
    intro out
    by_cases h1 : active (t + 1) out <;> by_cases h2 : (n : ℝ) ^ (eta0 / 10) < ((B ∩ out.raw).card : ℝ)
    · have h2' : (n : ℝ) ^ (eta0 / 10) ≤ ((out.raw ∩ B).card : ℝ) := by
        rw [Finset.inter_comm]
        exact h2.le
      simp [h1, h2, h2']
    · simp [h1, h2]
      split_ifs <;> norm_num
    · simp [h1]
    · simp [h1]
  refine hle.trans (hraw.trans ?_)
  calc
    (((cqOrder : ℝ) +
        c_short⁻¹ * (∑ r ∈ Finset.range (t + 1), (sc₀ n).increment r) / (sc₀ n).side *
          (B.card : ℝ)) / (n : ℝ) ^ (eta0 / 10)) ^ cqOrder *
        Real.exp (∑ j ∈ Finset.range (t + 1), E_bound j)
      ≤ (K ^ cqOrder * (n : ℝ) ^ (-20 : ℝ)) * Real.exp (certifiedHoverlapCap cqOrder) :=
        mul_le_mul hpow (Real.exp_le_exp.mpr hE_sum) (Real.exp_nonneg _)
          (mul_nonneg hKpow_pos.le (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    _ = (K ^ cqOrder * Real.exp (certifiedHoverlapCap cqOrder)) * (n : ℝ) ^ (-20 : ℝ) := by
      ring

/-! ### Unconditional union closure for `Comp.cq` -/

private noncomputable def cqConst : ℝ :=
  Classical.choose cq_single_check_tail_conditional

private theorem cqConst_spec :
    0 ≤ cqConst ∧
      ∀ᶠ n in atTop, ∀ t < R₀ n,
        ∀ j ∈ codedChecks (sc₀ n).grid (sc₀ n).grid,
          expectationFrom (sc₀ n) (fun out =>
              if goodBefore (sc₀ n) (P n) (t + 1) (t + 1) out ∧
                  (n : ℝ) ^ (eta0 / 10) <
                    ((hittingVertices (sc₀ n).grid j.1
                        (codedTrace (sc₀ n).grid j.2.1 j.2.2) ∩ out.raw).card : ℝ)
              then (1 : ℝ) else 0) (t + 1) 0 initial ≤
            cqConst * (n : ℝ) ^ (-20 : ℝ) :=
  Classical.choose_spec cq_single_check_tail_conditional

/-- Explicit vanishing upper bound on `∑ t < R₀ n, componentMass … Comp.cq`. -/
noncomputable def bCq (n : ℕ) : ℝ :=
  (R₀ n : ℝ) * (((codedChecks (sc₀ n).grid (sc₀ n).grid).card : ℝ) *
    cqConst * (n : ℝ) ^ (-20 : ℝ))

/-- Unconditional all-rounds first-failure mass bound for `Comp.cq`. -/
theorem cq_componentMass_sum_le :
    ∀ᶠ n in atTop,
      ∑ t ∈ Finset.range (R₀ n),
        componentMass compSet (compPred n) n t Comp.cq ≤ bCq n := by
  obtain ⟨hC_nn, htail⟩ := cqConst_spec
  filter_upwards [htail, certifiedSchedule_setup cutoff0 eta0] with n hsingle hsetup
  obtain ⟨_, _, hinc, hshort⟩ := hsetup
  let checks := codedChecks (sc₀ n).grid (sc₀ n).grid
  let Q (j : Point × Point × Point) (_q : ℕ) (s : State) : Prop :=
    ((hittingVertices (sc₀ n).grid j.1 (codedTrace (sc₀ n).grid j.2.1 j.2.2) ∩ s.raw).card : ℝ) ≤
      (n : ℝ) ^ (eta0 / 10)
  have hround : ∀ t ∈ Finset.range (R₀ n),
      componentMass compSet (compPred n) n t Comp.cq ≤
        (checks.card : ℝ) * cqConst * (n : ℝ) ^ (-20 : ℝ) := by
    intro t ht
    have htR : t < R₀ n := Finset.mem_range.mp ht
    have hcomp_eq : componentMass compSet (compPred n) n t Comp.cq =
        stoppedFailureMass (sc₀ n) (P n) (Cq n) t := by
      unfold componentMass P compPred
      rfl
    rw [hcomp_eq]
    have hCq_eq : Cq n = fun q s => ∀ j ∈ checks, Q j q s := rfl
    rw [hCq_eq]
    refine (stoppedFailureMass_le_finset checks (P n) Q (sc₀ n) t hinc hshort).trans ?_
    have hterm : ∀ j ∈ checks,
        stoppedFailureMass (sc₀ n) (P n) (Q j) t ≤ cqConst * (n : ℝ) ^ (-20 : ℝ) := by
      intro j hj
      refine le_trans ?_ (hsingle t htR j hj)
      unfold stoppedFailureMass
      apply expectationFrom_le_of_le (sc₀ n) _ _ (t + 1) 0 initial
        (fun r _ _ => hinc r) (fun r _ _ => hshort r) (fun _ => zero_le_one)
      intro out
      by_cases h : GoodPrefix (sc₀ n) (P n) t out ∧ ¬ Q j (t + 1) out
      · have hg : goodBefore (sc₀ n) (P n) (t + 1) (t + 1) out :=
          (goodBefore_target (sc₀ n) (P n) (t + 1) out).mpr (by simpa using h.1)
        have hlt : (n : ℝ) ^ (eta0 / 10) <
            ((hittingVertices (sc₀ n).grid j.1
                (codedTrace (sc₀ n).grid j.2.1 j.2.2) ∩ out.raw).card : ℝ) := by
          have h2 := h.2
          dsimp [Q] at h2
          push Not at h2
          exact h2
        rw [ite_eq_left h, ite_eq_left ⟨hg, hlt⟩]
      · rw [ite_eq_right h]
        split_ifs <;> norm_num
    calc
      ∑ j ∈ checks, stoppedFailureMass (sc₀ n) (P n) (Q j) t
        ≤ ∑ _j ∈ checks, cqConst * (n : ℝ) ^ (-20 : ℝ) := Finset.sum_le_sum hterm
      _ = (checks.card : ℝ) * cqConst * (n : ℝ) ^ (-20 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
  calc
    ∑ t ∈ Finset.range (R₀ n), componentMass compSet (compPred n) n t Comp.cq
      ≤ ∑ _t ∈ Finset.range (R₀ n),
          ((checks.card : ℝ) * cqConst * (n : ℝ) ^ (-20 : ℝ)) :=
        Finset.sum_le_sum hround
    _ = bCq n := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rfl

theorem bCq_tendsto_zero : Tendsto bCq atTop (𝓝 0) := by
  have hlim := g1a_remainder_sum_tendsto_zero cqConst cqConst_spec.1
  refine hlim.congr' ?_
  filter_upwards with n
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rfl

end NibbleCqClosure

import NibbleG3AssemblyPath

/-! Unconditional all-rounds first-failure mass closure for `Comp.g3`:
    - `bG3 (n : ℕ) : ℝ`
    - `g3_componentMass_sum_le`
    - `bG3_tendsto_zero` -/

set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false
set_option maxHeartbeats 600000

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
open NibblePhiBounds NibbleMedDirectionBudget
open NibbleG4RoundDrift NibbleG4PredictableStep NibbleG4CertifiedRoundDrift
open NibbleG4FreedmanRates NibbleFreedmanFirstFailure NibbleCqClosure
open NibbleBitExposure NibbleBitRoundLaw NibbleBitCentering
open NibbleGammaSystem NibbleGammaPairBounds NibbleReplayBridge NibbleRoundDriftProbability
open NibbleP1DirectionSplit NibbleRound0Codegree
open NibbleCertifiedActiveCountClosure NibbleG3shortClosure NibbleG3shortFreedman
open NibbleG3shortBitExposure NibbleG3UpperBridge NibbleG3Observable NibbleG3LineFactor
open NibbleG3Proxy NibbleG3Drift NibbleG3DriftBudget NibbleG3BitExposure NibbleG3Ex2
open NibbleG3JumpBounds NibbleG3Variation NibbleG3AssemblyPath
open PrimitiveLineDivisors PrimitiveLineHarmonic GridCodegreeGrouping
open SubPoissonDominance SubPoissonMomentClosures
open Bench.Tier1ODE NoThreeInLine.HarmonicLine Filter
open scoped BigOperators Classical Topology

namespace NibbleG3Assembly

private noncomputable abbrev sc₀ (n : ℕ) : Schedule := certifiedSchedule cutoff0 eta0 n

private noncomputable abbrev R₀ (n : ℕ) : ℕ := certifiedRounds eta0 n

attribute [local irreducible] certifiedSchedule
attribute [local irreducible] orderedPieces fullLeaves StaticDensityCertificate.matrix
attribute [local irreducible] stages subdividedStages shortDirections
attribute [local irreducible] certifiedPlan certifiedStages schedule

/-- Explicit polynomial cardinality bound on `shortDirections A`. -/
theorem shortDirections_card_le (A : ℕ) :
    (shortDirections A).card ≤ (2 * A + 1) ^ 2 := by
  have hsub : shortDirections A ⊆
      Finset.Icc (-(A : ℤ)) (A : ℤ) ×ˢ Finset.Icc (-(A : ℤ)) (A : ℤ) := by
    intro d hd
    obtain ⟨hsize, _, _⟩ := mem_shortDirections_iff.mp hd
    unfold directionSize at hsize
    have h1 : d.1.natAbs ≤ A := le_trans (le_max_left _ _) hsize
    have h2 : d.2.natAbs ≤ A := le_trans (le_max_right _ _) hsize
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    constructor <;> constructor <;> omega
  calc
    (shortDirections A).card
      ≤ (Finset.Icc (-(A : ℤ)) (A : ℤ) ×ˢ Finset.Icc (-(A : ℤ)) (A : ℤ)).card :=
        Finset.card_le_card hsub
    _ = (Finset.Icc (-(A : ℤ)) (A : ℤ)).card * (Finset.Icc (-(A : ℤ)) (A : ℤ)).card :=
        Finset.card_product _ _
    _ = (2 * A + 1) ^ 2 := by
        rw [Int.card_Icc]
        have h : ((A : ℤ) + 1 - -(A : ℤ)).toNat = 2 * A + 1 := by omega
        rw [h, sq]

/-- Explicit vanishing upper bound on `∑ t < R₀ n, componentMass … Comp.g3`. -/
noncomputable def bG3 (n : ℕ) : ℝ :=
  bCq n + (R₀ n : ℝ) * (27 * (n : ℝ) ^ (-21 : ℝ))

/-- Unconditional all-rounds first-failure mass bound for `Comp.g3`. -/
theorem g3_componentMass_sum_le :
    ∀ᶠ n : ℕ in atTop,
      ∑ t ∈ Finset.range (R₀ n),
        componentMass compSet (compPred n) n t Comp.g3 ≤ bG3 n := by
  have hex2_small : ∀ᶠ n : ℕ in atTop,
      (R₀ n : ℝ) * (n : ℝ) * (n : ℝ) ^ (-30 : ℝ) ≤ (n : ℝ) ^ (-25 : ℝ) := by
    have hlim := eventually_round_sum_power_tendsto_zero (C := 1) (A := 4)
      zero_le_one (by norm_num [eta0])
    filter_upwards [hlim.eventually_le_const zero_lt_one, eventually_ge_atTop (1 : ℕ)] with n hle hn1
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    calc
      (R₀ n : ℝ) * (n : ℝ) * (n : ℝ) ^ (-30 : ℝ)
        = ((R₀ n : ℝ) * (1 * (n : ℝ) ^ (-(4 : ℝ)))) * (n : ℝ) ^ (-25 : ℝ) := by
          rw [one_mul, mul_assoc ((R₀ n : ℝ)), mul_assoc ((R₀ n : ℝ))]
          congr 1
          calc
            (n : ℝ) * (n : ℝ) ^ (-30 : ℝ)
              = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-30 : ℝ) := by rw [Real.rpow_one]
            _ = (n : ℝ) ^ ((1 : ℝ) + (-30 : ℝ)) := (Real.rpow_add hn_pos _ _).symm
            _ = (n : ℝ) ^ (-(4 : ℝ) + (-25 : ℝ)) := by congr 1; norm_num
            _ = (n : ℝ) ^ (-(4 : ℝ)) * (n : ℝ) ^ (-25 : ℝ) := Real.rpow_add hn_pos _ _
      _ ≤ 1 * (n : ℝ) ^ (-25 : ℝ) :=
          mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ (-25 : ℝ) := one_mul _
  filter_upwards [g3_componentMass_le_weightedUpper, g3LineUpperCq_stoppedFailureMass_le,
    cq_componentMass_sum_le, certifiedSchedule_setup cutoff0 eta0, hex2_small,
    eventually_ge_atTop (1 : ℕ)] with
    n hbridge hsingle hcq hsetup hex2_sm hn1
  obtain ⟨_, _, hinc, hshort⟩ := hsetup
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  let medDirs := (shortDirections (aStar0 n)).filter (fun d => cutoff0 < directionSize d)
  let I := RawNibbleTarget.grid n ×ˢ medDirs
  have hmed_card : medDirs.card ≤ 9 * n ^ 2 := by
    have ha : aStar0 n ≤ n := NibbleConcreteG1G2G3G4Defs.aStar0_le_side hn1
    have h1 : medDirs.card ≤ (shortDirections (aStar0 n)).card := Finset.card_filter_le _ _
    have h2 : (shortDirections (aStar0 n)).card ≤ (2 * aStar0 n + 1) ^ 2 :=
      shortDirections_card_le (aStar0 n)
    have h3 : (2 * aStar0 n + 1) ^ 2 ≤ (3 * n) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    have h4 : (3 * n) ^ 2 = 9 * n ^ 2 := by ring
    omega
  have hI_card : (I.card : ℝ) ≤ 9 * (n : ℝ) ^ (4 : ℝ) := by
    have hgrid_card : (RawNibbleTarget.grid n).card = n * n := by
      simp [RawNibbleTarget.grid]
    have hnat : I.card ≤ 9 * n ^ 4 := by
      rw [Finset.card_product, hgrid_card]
      calc
        n * n * medDirs.card ≤ n * n * (9 * n ^ 2) := Nat.mul_le_mul_left _ hmed_card
        _ = 9 * n ^ 4 := by ring
    have hreal : (I.card : ℝ) ≤ (9 * n ^ 4 : ℕ) := by exact_mod_cast hnat
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using hreal
  have hround : ∀ t ∈ Finset.range (R₀ n),
      componentMass compSet (compPred n) n t Comp.g3 ≤
        componentMass compSet (compPred n) n t Comp.cq +
          27 * (n : ℝ) ^ (-21 : ℝ) := by
    intro t ht
    have htR : t < R₀ n := Finset.mem_range.mp ht
    have hcomp_cq : componentMass compSet (compPred n) n t Comp.cq =
        stoppedFailureMass (sc₀ n) (P n) (Cq n) t := rfl
    rw [hcomp_cq]
    refine (hbridge t).trans ?_
    have hsplit : stoppedFailureMass (sc₀ n) (P n) (weightedG3Upper n) t ≤
        stoppedFailureMass (sc₀ n) (P n) (Cq n) t +
          stoppedFailureMass (sc₀ n) (P n) (fun q s => ∀ p ∈ I, g3LineUpperCq n p.1 p.2 q s) t := by
      unfold stoppedFailureMass
      rw [← SubPoissonMomentClosures.expectationFrom_add]
      apply expectationFrom_le_of_le (sc₀ n) _ _ (t + 1) 0 initial
        (fun j _ _ => hinc j) (fun j _ _ => hshort j) (fun _ => zero_le_one)
      intro out
      by_cases hgp : GoodPrefix (sc₀ n) (P n) t out
      · by_cases hw3 : weightedG3Upper n (t + 1) out
        · simp [hgp, hw3]
          split_ifs <;> norm_num
        · rw [ite_eq_left ⟨hgp, hw3⟩]
          by_cases hcq_out : Cq n (t + 1) out
          · have hnot_all : ¬ ∀ p ∈ I, g3LineUpperCq n p.1 p.2 (t + 1) out := by
              intro hall
              apply hw3
              intro v hv d hd
              exact hall (v, d) (Finset.mem_product.mpr ⟨hv, hd⟩) hcq_out
            rw [ite_eq_right (fun h => h.2 hcq_out), ite_eq_left ⟨hgp, hnot_all⟩, zero_add]
          · rw [ite_eq_left ⟨hgp, hcq_out⟩]
            split_ifs <;> norm_num
      · simp [hgp]
    refine hsplit.trans (add_le_add le_rfl ?_)
    have hunion := stoppedFailureMass_le_card_mul I (P n) (fun p => g3LineUpperCq n p.1 p.2)
      (sc₀ n) t (3 * (n : ℝ) ^ (-25 : ℝ)) hinc hshort (fun p hp => by
        obtain ⟨hv, hd⟩ := Finset.mem_product.mp hp
        have h1 := hsingle t htR p.1 hv p.2 hd
        linarith)
    refine hunion.trans ?_
    calc
      (I.card : ℝ) * (3 * (n : ℝ) ^ (-25 : ℝ))
        ≤ (9 * (n : ℝ) ^ (4 : ℝ)) * (3 * (n : ℝ) ^ (-25 : ℝ)) :=
          mul_le_mul_of_nonneg_right hI_card (by positivity)
      _ = 27 * ((n : ℝ) ^ (4 : ℝ) * (n : ℝ) ^ (-25 : ℝ)) := by ring
      _ = 27 * (n : ℝ) ^ (-21 : ℝ) := by
          rw [← Real.rpow_add hn_pos]; norm_num
  calc
    ∑ t ∈ Finset.range (R₀ n), componentMass compSet (compPred n) n t Comp.g3
      ≤ ∑ t ∈ Finset.range (R₀ n),
          (componentMass compSet (compPred n) n t Comp.cq + 27 * (n : ℝ) ^ (-21 : ℝ)) :=
        Finset.sum_le_sum hround
    _ = (∑ t ∈ Finset.range (R₀ n), componentMass compSet (compPred n) n t Comp.cq) +
          (R₀ n : ℝ) * (27 * (n : ℝ) ^ (-21 : ℝ)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ bG3 n := add_le_add hcq le_rfl

/-- The explicit upper bound `bG3 n` vanishes as `n → ∞`. -/
theorem bG3_tendsto_zero : Tendsto bG3 atTop (𝓝 0) := by
  have h1 := bCq_tendsto_zero
  have h2 := eventually_round_sum_power_tendsto_zero
    (C := 27) (A := 21) (by norm_num) (by norm_num [eta0])
  have hsum : Tendsto (fun n => bCq n + (R₀ n : ℝ) * (27 * (n : ℝ) ^ (-21 : ℝ))) atTop (𝓝 0) := by
    simpa only [R₀, add_zero] using h1.add h2
  exact hsum

end NibbleG3Assembly

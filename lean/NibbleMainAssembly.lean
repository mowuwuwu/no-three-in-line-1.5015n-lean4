import CertificateConcretePrefixAlpha
import NibbleRawCountClosure
import CertificateChordIntegral
import NibbleConcreteEventOneClosure
import NibbleConcreteG2Closure
import NibbleRawStepClosure
import NibbleConcreteG3HarmonicAndPlanClosure
import CertificateHybridVerifier

/-! Top-level unified formalization assembly combining:
- `CertificateLeafAlphaBridge` (B01 `[0, 1)^2` quadrature soundness `α ≤ 249/250` on `fullLeaves`),
- `CertificateScheduleSetup.certifiedSchedule` (621,753-leaf sorted rectangular schedule),
- `NibbleG1G2Closure`, `NibbleG3G4Closure`, `NibbleRawCountClosure`, `NibbleAsymptoticRates`,
  and `NibbleRoundClosures` (`certified_eventually_target_of_weighted_caps`). -/

open GridLineSupports RawNibbleProcess RawNibbleLaw
open NibbleConcreteInstantiation CertificateScheduleSetup
open NibbleRoundClosures NibbleRawCountClosure
open CertificateLeafPartition CertificateLeafAlphaBridge
open Filter
open scoped BigOperators Topology Classical

namespace NibbleMainAssembly

/-- Top-level §4.6 target assembly on the certified 621,753-leaf M96 schedule,
combining polynomial G1–G4 round-failure decay, step-plus-plan raw density errors,
and logarithmic neighborhood conflict-deletion weights. -/
theorem certified_target_of_step_and_plan_closures
    (cutoff : ℕ) {η C_bad b C_step c_step C_plan c_plan B C_w : ℝ}
    (hη : 0 < η) (hC_bad : 0 ≤ C_bad) (hb : η / 5 < b)
    (hC_step : 0 ≤ C_step) (hc_step : 0 < c_step)
    (hC_plan : 0 ≤ C_plan) (hc_plan : 0 < c_plan)
    (hB : 0 ≤ B) (hCw : 0 ≤ C_w)
    (G1 G2 G3 G4 : ℕ → ℕ → State → Prop)
    (ε1 ε2 ε3 ε4 : ℕ → ℕ → ℝ)
    (δ_step δ_plan : ℕ → ℝ)
    (expectedSum : ℕ → State → ℝ)
    (hBadRate : ∀ᶠ n in atTop, ∀ t < certifiedRounds η n,
      ε1 n t + ε2 n t + ε3 n t + ε4 n t ≤ C_bad * (n : ℝ) ^ (-b))
    (hStepRate : ∀ᶠ n in atTop,
      0 ≤ δ_step n ∧ δ_step n ≤ 1 ∧ δ_step n ≤ C_step * (n : ℝ) ^ (-c_step))
    (hPlanRate : ∀ᶠ n in atTop,
      0 ≤ δ_plan n ∧ δ_plan n ≤ C_plan * (n : ℝ) ^ (-c_plan))
    (hMass : ∀ᶠ n in atTop, (∑ t ∈ Finset.range (certifiedRounds η n),
      (certifiedSchedule cutoff η n).increment t) ≤ B)
    (hBudgets : ∀ᶠ n in atTop,
      (∀ t, 0 ≤ ε1 n t) ∧ (∀ t, 0 ≤ ε2 n t) ∧
      (∀ t, 0 ≤ ε3 n t) ∧ (∀ t, 0 ≤ ε4 n t) ∧
      (G1 n 0 initial ∧ G2 n 0 initial ∧ G3 n 0 initial ∧ G4 n 0 initial) ∧
      (∀ t s bits,
        (G1 n (t + 1) (transition (certifiedSchedule cutoff η n) t s bits) ∧
         G2 n (t + 1) (transition (certifiedSchedule cutoff η n) t s bits) ∧
         G3 n (t + 1) (transition (certifiedSchedule cutoff η n) t s bits) ∧
         G4 n (t + 1) (transition (certifiedSchedule cutoff η n) t s bits)) →
        (G1 n t s ∧ G2 n t s ∧ G3 n t s ∧ G4 n t s)) ∧
      (∀ t < certifiedRounds η n, ∀ s, Reachable (certifiedSchedule cutoff η n) t 0 initial s →
        (G1 n t s ∧ G2 n t s ∧ G3 n t s ∧ G4 n t s) →
        (∑ bits : (certifiedSchedule cutoff η n).grid → Bool,
          roundLaw (certifiedSchedule cutoff η n) t s bits *
            (if G1 n (t + 1) (transition (certifiedSchedule cutoff η n) t s bits)
             then (0 : ℝ) else 1)) ≤ ε1 n t) ∧
      (∀ t < certifiedRounds η n, ∀ s, Reachable (certifiedSchedule cutoff η n) t 0 initial s →
        (G1 n t s ∧ G2 n t s ∧ G3 n t s ∧ G4 n t s) →
        (∑ bits : (certifiedSchedule cutoff η n).grid → Bool,
          roundLaw (certifiedSchedule cutoff η n) t s bits *
            (if G2 n (t + 1) (transition (certifiedSchedule cutoff η n) t s bits)
             then (0 : ℝ) else 1)) ≤ ε2 n t) ∧
      (∀ t < certifiedRounds η n, ∀ s, Reachable (certifiedSchedule cutoff η n) t 0 initial s →
        (G1 n t s ∧ G2 n t s ∧ G3 n t s ∧ G4 n t s) →
        (∑ bits : (certifiedSchedule cutoff η n).grid → Bool,
          roundLaw (certifiedSchedule cutoff η n) t s bits *
            (if G3 n (t + 1) (transition (certifiedSchedule cutoff η n) t s bits)
             then (0 : ℝ) else 1)) ≤ ε3 n t) ∧
      (∀ t < certifiedRounds η n, ∀ s, Reachable (certifiedSchedule cutoff η n) t 0 initial s →
        (G1 n t s ∧ G2 n t s ∧ G3 n t s ∧ G4 n t s) →
        (∑ bits : (certifiedSchedule cutoff η n).grid → Bool,
          roundLaw (certifiedSchedule cutoff η n) t s bits *
            (if G4 n (t + 1) (transition (certifiedSchedule cutoff η n) t s bits)
             then (0 : ℝ) else 1)) ≤ ε4 n t))
    (hRawStep : ∀ᶠ n in atTop, ∀ out : State,
      (G1 n (certifiedRounds η n) out ∧ G2 n (certifiedRounds η n) out ∧
       G3 n (certifiedRounds η n) out ∧ G4 n (certifiedRounds η n) out) →
      (1 - δ_step n) * expectedSum n out ≤ (out.raw.card : ℝ))
    (hPlanEst : ∀ᶠ n in atTop, ∀ out : State,
      (G1 n (certifiedRounds η n) out ∧ G2 n (certifiedRounds η n) out ∧
       G3 n (certifiedRounds η n) out ∧ G4 n (certifiedRounds η n) out) →
      (1 - δ_plan n) * (144193 / 96000 : ℝ) * n ≤ expectedSum n out)
    (hWeights : ∀ᶠ n in atTop, ∀ t < certifiedRounds η n, ∀ s,
      Reachable (certifiedSchedule cutoff η n) t 0 initial s →
      (G1 n t s ∧ G2 n t s ∧ G3 n t s ∧ G4 n t s) →
      ∃ D Q : ℝ, 0 ≤ D ∧ 0 ≤ Q ∧ D + Q ≤ C_w * Real.log (n : ℝ) ∧
        (∀ w ∈ candidates (certifiedSchedule cutoff η n) t s,
          NibbleClosuresG2Conflict.candidateActiveWeight (certifiedSchedule cutoff η n) t s w ≤ D) ∧
        (∀ w ∈ candidates (certifiedSchedule cutoff η n) t s,
          NibbleClosuresG2Conflict.candidateCodegreeWeight (certifiedSchedule cutoff η n) t s w ≤ Q) ∧
        NibbleGammaEventOne.hittingWeight (certifiedSchedule cutoff η n) t s
          ((certifiedSchedule cutoff η n).rectangle t) ≤ 2 * (n : ℝ)) :
    ∀ᶠ n in atTop, GridDensityTarget.target n := by
  let δraw : ℕ → ℝ := fun n => δ_step n + δ_plan n
  let c_raw : ℝ := min c_step c_plan
  have hc_raw : 0 < c_raw := lt_min hc_step hc_plan
  have hRawRate : ∀ᶠ n in atTop, 0 ≤ δraw n ∧ δraw n ≤ (C_step + C_plan) * (n : ℝ) ^ (-c_raw) := by
    filter_upwards [hStepRate, hPlanRate, eventually_ge_atTop (1 : ℕ)] with n hs hp hn1
    have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hs_le : (n : ℝ) ^ (-c_step) ≤ (n : ℝ) ^ (-c_raw) :=
      Real.rpow_le_rpow_of_exponent_le hn1R (neg_le_neg (min_le_left _ _))
    have hp_le : (n : ℝ) ^ (-c_plan) ≤ (n : ℝ) ^ (-c_raw) :=
      Real.rpow_le_rpow_of_exponent_le hn1R (neg_le_neg (min_le_right _ _))
    refine ⟨add_nonneg hs.1 hp.1, ?_⟩
    calc
      δ_step n + δ_plan n
          ≤ C_step * (n : ℝ) ^ (-c_step) + C_plan * (n : ℝ) ^ (-c_plan) :=
            add_le_add hs.2.2 hp.2
      _ ≤ C_step * (n : ℝ) ^ (-c_raw) + C_plan * (n : ℝ) ^ (-c_raw) :=
            add_le_add (mul_le_mul_of_nonneg_left hs_le hC_step)
              (mul_le_mul_of_nonneg_left hp_le hC_plan)
      _ = (C_step + C_plan) * (n : ℝ) ^ (-c_raw) := by ring
  have hRaw : ∀ᶠ n in atTop, ∀ out : State,
      (G1 n (certifiedRounds η n) out ∧ G2 n (certifiedRounds η n) out ∧
       G3 n (certifiedRounds η n) out ∧ G4 n (certifiedRounds η n) out) →
      (1 - δraw n) * (144193 / 96000 : ℝ) * n ≤ (out.raw.card : ℝ) := by
    filter_upwards [hStepRate, hPlanRate, hRawStep, hPlanEst] with n hs hp hrs hpe out hout
    exact raw_card_density_of_step_and_plan_errors hs.1 hp.1 hs.2.1 (hrs out hout) (hpe out hout)
  exact certified_eventually_target_of_weighted_caps cutoff hη hC_bad hb
    (add_nonneg hC_step hC_plan) hc_raw hB hCw G1 G2 G3 G4 ε1 ε2 ε3 ε4 δraw
    hBadRate hRawRate hMass hBudgets hRaw hWeights

/-- Concrete `cutoff0, eta0` assembly wrapping `certified_target_of_step_and_plan_closures`,
discharging `deltaStep` (`C_step = 1, c_step = 1/8`) and wiring the `B01` source-leaf
verification (`CertificateConcretePrefixAlpha.wavefrontAlpha_le_of_source_bounds`). -/
theorem certified_target_of_concrete_closures
    {C_bad b C_plan c_plan B C_w : ℝ}
    (hC_bad : 0 ≤ C_bad) (hb : NibbleConcreteG1G2G3G4Defs.eta0 / 5 < b)
    (hC_plan : 0 ≤ C_plan) (hc_plan : 0 < c_plan)
    (hB : 0 ≤ B) (hCw : 0 ≤ C_w)
    (hBounds : CertificateConcretePrefixAlpha.SourceWavefrontBounds)
    (G1 G2 G3 G4 : ℕ → ℕ → State → Prop)
    (ε1 ε2 ε3 ε4 : ℕ → ℕ → ℝ)
    (δ_plan : ℕ → ℝ)
    (hBadRate : ∀ᶠ n in atTop, ∀ t < certifiedRounds NibbleConcreteG1G2G3G4Defs.eta0 n,
      ε1 n t + ε2 n t + ε3 n t + ε4 n t ≤ C_bad * (n : ℝ) ^ (-b))
    (hPlanRate : ∀ᶠ n in atTop,
      0 ≤ δ_plan n ∧ δ_plan n ≤ C_plan * (n : ℝ) ^ (-c_plan))
    (hMass : ∀ᶠ n in atTop, (∑ t ∈ Finset.range (certifiedRounds NibbleConcreteG1G2G3G4Defs.eta0 n),
      (certifiedSchedule NibbleConcreteG1G2G3G4Defs.cutoff0 NibbleConcreteG1G2G3G4Defs.eta0 n).increment t) ≤ B)
    (hBudgets : ∀ᶠ n in atTop,
      (∀ t, 0 ≤ ε1 n t) ∧ (∀ t, 0 ≤ ε2 n t) ∧
      (∀ t, 0 ≤ ε3 n t) ∧ (∀ t, 0 ≤ ε4 n t) ∧
      (G1 n 0 initial ∧ G2 n 0 initial ∧ G3 n 0 initial ∧ G4 n 0 initial) ∧
      (∀ t s bits,
        (G1 n (t + 1) (transition (certifiedSchedule NibbleConcreteG1G2G3G4Defs.cutoff0 NibbleConcreteG1G2G3G4Defs.eta0 n) t s bits) ∧
         G2 n (t + 1) (transition (certifiedSchedule NibbleConcreteG1G2G3G4Defs.cutoff0 NibbleConcreteG1G2G3G4Defs.eta0 n) t s bits) ∧
         G3 n (t + 1) (transition (certifiedSchedule NibbleConcreteG1G2G3G4Defs.cutoff0 NibbleConcreteG1G2G3G4Defs.eta0 n) t s bits) ∧
         G4 n (t + 1) (transition (certifiedSchedule NibbleConcreteG1G2G3G4Defs.cutoff0 NibbleConcreteG1G2G3G4Defs.eta0 n) t s bits)) →
        (G1 n t s ∧ G2 n t s ∧ G3 n t s ∧ G4 n t s)) ∧
      (∀ t < certifiedRounds NibbleConcreteG1G2G3G4Defs.eta0 n, ∀ s,
        Reachable (certifiedSchedule NibbleConcreteG1G2G3G4Defs.cutoff0 NibbleConcreteG1G2G3G4Defs.eta0 n) t 0 initial s →
        (G1 n t s ∧ G2 n t s ∧ G3 n t s ∧ G4 n t s) →
        (∑ bits : (certifiedSchedule NibbleConcreteG1G2G3G4Defs.cutoff0 NibbleConcreteG1G2G3G4Defs.eta0 n).grid → Bool,
          roundLaw (certifiedSchedule NibbleConcreteG1G2G3G4Defs.cutoff0 NibbleConcreteG1G2G3G4Defs.eta0 n) t s bits *
            (if G1 n (t + 1) (transition (certifiedSchedule NibbleConcreteG1G2G3G4Defs.cutoff0 NibbleConcreteG1G2G3G4Defs.eta0 n) t s bits)
             then (0 : ℝ) else 1)) ≤ ε1 n t) ∧
      (∀ t < certifiedRounds NibbleConcreteG1G2G3G4Defs.eta0 n, ∀ s,
        Reachable (certifiedSchedule NibbleConcreteG1G2G3G4Defs.cutoff0 NibbleConcreteG1G2G3G4Defs.eta0 n) t 0 initial s →
        (G1 n t s ∧ G2 n t s ∧ G3 n t s ∧ G4 n t s) →
        (∑ bits : (certifiedSchedule NibbleConcreteG1G2G3G4Defs.cutoff0 NibbleConcreteG1G2G3G4Defs.eta0 n).grid → Bool,
          roundLaw (certifiedSchedule NibbleConcreteG1G2G3G4Defs.cutoff0 NibbleConcreteG1G2G3G4Defs.eta0 n) t s bits *
            (if G2 n (t + 1) (transition (certifiedSchedule NibbleConcreteG1G2G3G4Defs.cutoff0 NibbleConcreteG1G2G3G4Defs.eta0 n) t s bits)
             then (0 : ℝ) else 1)) ≤ ε2 n t) ∧
      (∀ t < certifiedRounds NibbleConcreteG1G2G3G4Defs.eta0 n, ∀ s,
        Reachable (certifiedSchedule NibbleConcreteG1G2G3G4Defs.cutoff0 NibbleConcreteG1G2G3G4Defs.eta0 n) t 0 initial s →
        (G1 n t s ∧ G2 n t s ∧ G3 n t s ∧ G4 n t s) →
        (∑ bits : (certifiedSchedule NibbleConcreteG1G2G3G4Defs.cutoff0 NibbleConcreteG1G2G3G4Defs.eta0 n).grid → Bool,
          roundLaw (certifiedSchedule NibbleConcreteG1G2G3G4Defs.cutoff0 NibbleConcreteG1G2G3G4Defs.eta0 n) t s bits *
            (if G3 n (t + 1) (transition (certifiedSchedule NibbleConcreteG1G2G3G4Defs.cutoff0 NibbleConcreteG1G2G3G4Defs.eta0 n) t s bits)
             then (0 : ℝ) else 1)) ≤ ε3 n t) ∧
      (∀ t < certifiedRounds NibbleConcreteG1G2G3G4Defs.eta0 n, ∀ s,
        Reachable (certifiedSchedule NibbleConcreteG1G2G3G4Defs.cutoff0 NibbleConcreteG1G2G3G4Defs.eta0 n) t 0 initial s →
        (G1 n t s ∧ G2 n t s ∧ G3 n t s ∧ G4 n t s) →
        (∑ bits : (certifiedSchedule NibbleConcreteG1G2G3G4Defs.cutoff0 NibbleConcreteG1G2G3G4Defs.eta0 n).grid → Bool,
          roundLaw (certifiedSchedule NibbleConcreteG1G2G3G4Defs.cutoff0 NibbleConcreteG1G2G3G4Defs.eta0 n) t s bits *
            (if G4 n (t + 1) (transition (certifiedSchedule NibbleConcreteG1G2G3G4Defs.cutoff0 NibbleConcreteG1G2G3G4Defs.eta0 n) t s bits)
             then (0 : ℝ) else 1)) ≤ ε4 n t))
    (hRawStep : ∀ᶠ n in atTop, ∀ out : State,
      (G1 n (certifiedRounds NibbleConcreteG1G2G3G4Defs.eta0 n) out ∧
       G2 n (certifiedRounds NibbleConcreteG1G2G3G4Defs.eta0 n) out ∧
       G3 n (certifiedRounds NibbleConcreteG1G2G3G4Defs.eta0 n) out ∧
       G4 n (certifiedRounds NibbleConcreteG1G2G3G4Defs.eta0 n) out) →
      (1 - NibbleRawStepClosure.deltaStep n) *
        (∑ t ∈ Finset.range (certifiedRounds NibbleConcreteG1G2G3G4Defs.eta0 n),
          NibbleRawStepClosure.roundExpTrunc n t
            (run (certifiedSchedule NibbleConcreteG1G2G3G4Defs.cutoff0 NibbleConcreteG1G2G3G4Defs.eta0 n)
              (NibbleReplayHistory.decode out) t)) ≤ (out.raw.card : ℝ))
    (hPlanEst : ∀ᶠ n in atTop, ∀ out : State,
      (G1 n (certifiedRounds NibbleConcreteG1G2G3G4Defs.eta0 n) out ∧
       G2 n (certifiedRounds NibbleConcreteG1G2G3G4Defs.eta0 n) out ∧
       G3 n (certifiedRounds NibbleConcreteG1G2G3G4Defs.eta0 n) out ∧
       G4 n (certifiedRounds NibbleConcreteG1G2G3G4Defs.eta0 n) out) →
      (1 - δ_plan n) * (144193 / 96000 : ℝ) * n ≤
        (∑ t ∈ Finset.range (certifiedRounds NibbleConcreteG1G2G3G4Defs.eta0 n),
          NibbleRawStepClosure.roundExpTrunc n t
            (run (certifiedSchedule NibbleConcreteG1G2G3G4Defs.cutoff0 NibbleConcreteG1G2G3G4Defs.eta0 n)
              (NibbleReplayHistory.decode out) t)))
    (hWeights : ∀ᶠ n in atTop, ∀ t < certifiedRounds NibbleConcreteG1G2G3G4Defs.eta0 n, ∀ s,
      Reachable (certifiedSchedule NibbleConcreteG1G2G3G4Defs.cutoff0 NibbleConcreteG1G2G3G4Defs.eta0 n) t 0 initial s →
      (G1 n t s ∧ G2 n t s ∧ G3 n t s ∧ G4 n t s) →
      ∃ D Q : ℝ, 0 ≤ D ∧ 0 ≤ Q ∧ D + Q ≤ C_w * Real.log (n : ℝ) ∧
        (∀ w ∈ candidates (certifiedSchedule NibbleConcreteG1G2G3G4Defs.cutoff0 NibbleConcreteG1G2G3G4Defs.eta0 n) t s,
          NibbleClosuresG2Conflict.candidateActiveWeight
            (certifiedSchedule NibbleConcreteG1G2G3G4Defs.cutoff0 NibbleConcreteG1G2G3G4Defs.eta0 n) t s w ≤ D) ∧
        (∀ w ∈ candidates (certifiedSchedule NibbleConcreteG1G2G3G4Defs.cutoff0 NibbleConcreteG1G2G3G4Defs.eta0 n) t s,
          NibbleClosuresG2Conflict.candidateCodegreeWeight
            (certifiedSchedule NibbleConcreteG1G2G3G4Defs.cutoff0 NibbleConcreteG1G2G3G4Defs.eta0 n) t s w ≤ Q) ∧
        NibbleGammaEventOne.hittingWeight
          (certifiedSchedule NibbleConcreteG1G2G3G4Defs.cutoff0 NibbleConcreteG1G2G3G4Defs.eta0 n) t s
          ((certifiedSchedule NibbleConcreteG1G2G3G4Defs.cutoff0 NibbleConcreteG1G2G3G4Defs.eta0 n).rectangle t) ≤
          2 * (n : ℝ)) :
    ∀ᶠ n in atTop, GridDensityTarget.target n := by
  have _hAlpha : ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      CertificateHybridVerifier.wavefrontAlpha x y ≤ 249 / 250 :=
    fun x y hx0 hx1 hy0 hy1 =>
      CertificateConcretePrefixAlpha.wavefrontAlpha_le_of_source_bounds hBounds hx0 hx1 hy0 hy1
  have hStepRate : ∀ᶠ n in atTop,
      0 ≤ NibbleRawStepClosure.deltaStep n ∧ NibbleRawStepClosure.deltaStep n ≤ 1 ∧
        NibbleRawStepClosure.deltaStep n ≤ (1 : ℝ) * (n : ℝ) ^ (-(1 / 8 : ℝ)) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hnonneg : 0 ≤ NibbleRawStepClosure.deltaStep n := by
      unfold NibbleRawStepClosure.deltaStep
      exact Real.rpow_nonneg (by linarith) _
    have hle1 : NibbleRawStepClosure.deltaStep n ≤ 1 := by
      unfold NibbleRawStepClosure.deltaStep
      exact Real.rpow_le_one_of_one_le_of_nonpos hnR (by norm_num)
    exact ⟨hnonneg, hle1, by simp [NibbleRawStepClosure.deltaStep]⟩
  exact certified_target_of_step_and_plan_closures NibbleConcreteG1G2G3G4Defs.cutoff0
    NibbleConcreteG1G2G3G4Defs.eta0_pos hC_bad hb zero_le_one (by norm_num) hC_plan hc_plan
    hB hCw G1 G2 G3 G4 ε1 ε2 ε3 ε4 NibbleRawStepClosure.deltaStep δ_plan
    (fun n out => ∑ t ∈ Finset.range (certifiedRounds NibbleConcreteG1G2G3G4Defs.eta0 n),
      NibbleRawStepClosure.roundExpTrunc n t
        (run (certifiedSchedule NibbleConcreteG1G2G3G4Defs.cutoff0 NibbleConcreteG1G2G3G4Defs.eta0 n)
          (NibbleReplayHistory.decode out) t))
    hBadRate hStepRate hPlanRate hMass hBudgets hRawStep hPlanEst hWeights

end NibbleMainAssembly

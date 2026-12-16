import NibbleAsymptoticRates
import NibbleReplayBridge

/-! Round-level closures on `CertificateScheduleSetup.certifiedSchedule`:
1. Direct §4.6 deletion-expectation wrapper `certified_deleted_expectation_le`
   combining `NibbleConcreteInstantiation.certifiedSchedule_increment_le` with
   `NibbleClosuresG2Conflict.accumulated_deleted_expectation_le_of_weighted_caps`.
2. `certified_eventually_target_of_weighted_caps`: specializes
   `NibbleAsymptoticAssembly.eventually_target_of_estimates` using
   `NibbleAsymptoticRates.certified_round_budget_tendsto_zero` for survival
   and `NibbleClosuresG2Conflict.deletion_error_tendsto_zero` for §4.6 deletion. -/

open GridLineSupports RawNibbleProcess RawNibbleLaw
open NibbleConcreteInstantiation CertificateScheduleSetup NibbleAsymptoticRates
open NibbleMartingaleAssembly NibbleClosuresG2Conflict NibbleAsymptoticAssembly NibbleGammaEventOne
open Filter
open scoped BigOperators Topology Classical

namespace NibbleRoundClosures

section CertifiedDeletionAndTarget

theorem certified_deleted_expectation_le (cutoff n : ℕ) {η B C_w : ℝ}
    (hn : 1 ≤ (n : ℝ)) (hη : 0 < η) (_hB : 0 ≤ B) (hCw : 0 ≤ C_w)
    (good : ℕ → State → Prop)
    (hinc : ∀ t, 0 ≤ (certifiedSchedule cutoff η n).increment t)
    (hshort : ∀ t v, 0 ≤ (certifiedSchedule cutoff η n).shortSurvival t v)
    (hmono : ∀ t s bits,
      good (t + 1) (transition (certifiedSchedule cutoff η n) t s bits) → good t s)
    (hmass : (∑ t ∈ Finset.range (certifiedRounds η n),
      (certifiedSchedule cutoff η n).increment t) ≤ B)
    (hweights : ∀ t < certifiedRounds η n, ∀ s,
      Reachable (certifiedSchedule cutoff η n) t 0 initial s → good t s →
      ∃ D Q : ℝ, 0 ≤ D ∧ 0 ≤ Q ∧ D + Q ≤ C_w * Real.log (n : ℝ) ∧
        (∀ w ∈ candidates (certifiedSchedule cutoff η n) t s,
          candidateActiveWeight (certifiedSchedule cutoff η n) t s w ≤ D) ∧
        (∀ w ∈ candidates (certifiedSchedule cutoff η n) t s,
          candidateCodegreeWeight (certifiedSchedule cutoff η n) t s w ≤ Q) ∧
        hittingWeight (certifiedSchedule cutoff η n) t s
          ((certifiedSchedule cutoff η n).rectangle t) ≤ 2 * (n : ℝ)) :
    expectationFrom (certifiedSchedule cutoff η n) (fun out =>
        if good (certifiedRounds η n) out then ((out.raw \ retained out).card : ℝ) else 0)
        (certifiedRounds η n) 0 initial ≤
      (2 * B * (C_w * Real.log (n : ℝ)) * (n : ℝ) ^ (-η / 5)) * (n : ℝ) := by
  have hn_pos : 0 < n := by
    have : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn
    exact_mod_cast this
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn
  have hd0 : 0 ≤ (n : ℝ) ^ (-η / 5) := Real.rpow_nonneg (zero_le_one.trans hn) _
  have hd1 : (n : ℝ) ^ (-η / 5) ≤ 1 := by
    rw [← Real.rpow_zero (n : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  have hM0 : 0 ≤ C_w * Real.log (n : ℝ) := mul_nonneg hCw hlog_nn
  have hstep : ∀ t < certifiedRounds η n, (certifiedSchedule cutoff η n).increment t ≤ (n : ℝ) ^ (-η / 5) :=
    fun t _ => certifiedSchedule_increment_le cutoff η n t hn_pos
  have hacc := accumulated_deleted_expectation_le_of_weighted_caps
    (certifiedSchedule cutoff η n) good (certifiedRounds η n) hd0 hd1 hM0 hinc hshort hmono
    hstep hmass hweights
  have hside : (certifiedSchedule cutoff η n).side = n := rfl
  rwa [hside] at hacc

/-- Target theorem on `certifiedSchedule` directly from:
1. G1–G4 per-round budgets `ε1..ε4 ≤ C_bad * n^(-b)` (`η/5 < b`),
2. Raw cardinality concentration error `δraw ≤ C_raw * n^(-c_raw)`,
3. Weighted conflict caps `D + Q ≤ C_w * log n`, `hittingWeight ≤ 2 * n`, and total mass `≤ B`. -/
theorem certified_eventually_target_of_weighted_caps
    (cutoff : ℕ) {η C_bad b C_raw c_raw B C_w : ℝ}
    (hη : 0 < η) (hC_bad : 0 ≤ C_bad) (hb : η / 5 < b)
    (_hC_raw : 0 ≤ C_raw) (hc_raw : 0 < c_raw)
    (hB : 0 ≤ B) (hCw : 0 ≤ C_w)
    (G1 G2 G3 G4 : ℕ → ℕ → State → Prop)
    (ε1 ε2 ε3 ε4 : ℕ → ℕ → ℝ)
    (δraw : ℕ → ℝ)
    (hBadRate : ∀ᶠ n in atTop, ∀ t < certifiedRounds η n,
      ε1 n t + ε2 n t + ε3 n t + ε4 n t ≤ C_bad * (n : ℝ) ^ (-b))
    (hRawRate : ∀ᶠ n in atTop, 0 ≤ δraw n ∧ δraw n ≤ C_raw * (n : ℝ) ^ (-c_raw))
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
    (hRaw : ∀ᶠ n in atTop, ∀ out : State,
      (G1 n (certifiedRounds η n) out ∧ G2 n (certifiedRounds η n) out ∧
       G3 n (certifiedRounds η n) out ∧ G4 n (certifiedRounds η n) out) →
      (1 - δraw n) * (144193 / 96000 : ℝ) * n ≤ (out.raw.card : ℝ))
    (hWeights : ∀ᶠ n in atTop, ∀ t < certifiedRounds η n, ∀ s,
      Reachable (certifiedSchedule cutoff η n) t 0 initial s →
      (G1 n t s ∧ G2 n t s ∧ G3 n t s ∧ G4 n t s) →
      ∃ D Q : ℝ, 0 ≤ D ∧ 0 ≤ Q ∧ D + Q ≤ C_w * Real.log (n : ℝ) ∧
        (∀ w ∈ candidates (certifiedSchedule cutoff η n) t s,
          candidateActiveWeight (certifiedSchedule cutoff η n) t s w ≤ D) ∧
        (∀ w ∈ candidates (certifiedSchedule cutoff η n) t s,
          candidateCodegreeWeight (certifiedSchedule cutoff η n) t s w ≤ Q) ∧
        hittingWeight (certifiedSchedule cutoff η n) t s
          ((certifiedSchedule cutoff η n).rectangle t) ≤ 2 * (n : ℝ)) :
    ∀ᶠ n in atTop, GridDensityTarget.target n := by
  let jointGood : ℕ → ℕ → State → Prop := fun n t s =>
    G1 n t s ∧ G2 n t s ∧ G3 n t s ∧ G4 n t s
  have hBadLim : Tendsto (fun n => ∑ t ∈ Finset.range (certifiedRounds η n),
      (ε1 n t + ε2 n t + ε3 n t + ε4 n t)) atTop (𝓝 0) := by
    refine certified_round_budget_tendsto_zero hη hC_bad hb ε1 ε2 ε3 ε4 ?_ hBadRate
    filter_upwards [hBudgets] with n hb' t _
    exact add_nonneg (add_nonneg (add_nonneg (hb'.1 t) (hb'.2.1 t)) (hb'.2.2.1 t)) (hb'.2.2.2.1 t)
  have hRawLim : Tendsto δraw atTop (𝓝 0) := by
    refine tendsto_zero_of_eventually_nonneg_le
      (hRawRate.mono fun _ h => h.1) (hRawRate.mono fun _ h => h.2) ?_
    simpa only [mul_zero] using (tendsto_natCast_rpow_neg_atTop hc_raw).const_mul C_raw
  have hDelLim : Tendsto (fun n : ℕ =>
      (2 * B * C_w) * ((n : ℝ) ^ (-η / 5) * Real.log n)) atTop (𝓝 0) :=
    deletion_error_tendsto_zero hη
  refine eventually_target_of_estimates (certifiedSchedule cutoff η) (certifiedRounds η)
    (fun n out => jointGood n (certifiedRounds η n) out)
    (fun n => ∑ t ∈ Finset.range (certifiedRounds η n), (ε1 n t + ε2 n t + ε3 n t + ε4 n t))
    δraw
    (fun n : ℕ => (2 * B * C_w) * ((n : ℝ) ^ (-η / 5) * Real.log n))
    hBadLim hRawLim hDelLim (certifiedSchedule_setup cutoff η) ?_ hRaw ?_
  · filter_upwards [certifiedSchedule_setup cutoff η, hBudgets] with n hn hb'
    rcases hn with ⟨_, _, hinc, hshort⟩
    rcases hb' with ⟨hε1, hε2, hε3, hε4, hgood0, _, hG1, hG2, hG3, hG4⟩
    refine (joint_good_survival_ge (certifiedSchedule cutoff η n) (G1 n) (G2 n) (G3 n) (G4 n)
      (ε1 n) (ε2 n) (ε3 n) (ε4 n) hε1 hε2 hε3 hε4 hinc hshort (certifiedRounds η n)
      hgood0 hG1 hG2 hG3 hG4).trans_eq ?_
    refine congrArg (fun f => expectationFrom (certifiedSchedule cutoff η n) f (certifiedRounds η n) 0 initial) ?_
    funext out
    by_cases hg : jointGood n (certifiedRounds η n) out <;> simp [jointGood, hg]
  · filter_upwards [certifiedSchedule_setup cutoff η, hBudgets, hMass, hWeights,
      eventually_ge_atTop (1 : ℕ)] with n hn hb' hm hw hn1
    rcases hn with ⟨_, _, hinc, hshort⟩
    rcases hb' with ⟨_, _, _, _, _, hmono, _, _, _, _⟩
    have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hdel := certified_deleted_expectation_le cutoff n hn1R hη hB hCw (jointGood n)
      hinc hshort hmono hm hw
    refine hdel.trans_eq ?_
    ring

end CertifiedDeletionAndTarget

end NibbleRoundClosures

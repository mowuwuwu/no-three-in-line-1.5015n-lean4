import NibbleP0Exceptions
import NibbleCertifiedG4LongP1Closure

/-! Four-event union and all-round P0-count assembly.  The only input to the
    counting estimate is the single-target stopped-path theorem; in particular,
    neither the union bound nor the counting envelope uses geometry hypotheses. -/

set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false
set_option maxHeartbeats 350000

open GridLineSupports RawNibbleProcess RawNibbleLaw
open CertificateScheduleSetup NibbleConcreteInstantiation NibbleConcreteG1G2G3G4Defs
open CertificateLeafPartition CertificateRectangleSchedule NibblePlanBounds
open NibbleGammaEventOne NibbleConcreteG2Closure
open NibbleG4FirstFailure NibbleFirstFailureUnion NibbleAggregateClosure
open NibbleAggregatePlanClosure NibbleReachableExpectation NibbleReplayHistory
open NibbleCertifiedG4MedClosure NibbleFreedmanFirstFailure
open NibbleCertifiedActiveCountClosure NibbleQlongBitExposure
open NibbleQlongExceptions NibbleQlongJumpBounds NibbleP0MassBridge
open NibbleCertifiedG4LongP1Closure SubPoissonDominance SubPoissonMomentClosures Filter
open scoped BigOperators Classical Topology

namespace NibbleP0Assembly

private noncomputable abbrev sc₀ (n : ℕ) : Schedule := certifiedSchedule cutoff0 eta0 n

private noncomputable abbrev R₀ (n : ℕ) : ℕ := certifiedRounds eta0 n

attribute [local irreducible] certifiedSchedule
attribute [local irreducible] orderedPieces fullLeaves StaticDensityCertificate.matrix
attribute [local irreducible] stages subdividedStages
attribute [local irreducible] qlongExG2 qlongExLine qlongExAct qlongEx3

private noncomputable def indic (p : Prop) : ℝ := if p then 1 else 0

private theorem union_pair (p q : Prop) :
    indic (p ∨ q) ≤ indic p + indic q := by
  unfold indic
  by_cases hp : p <;> by_cases hq : q <;> norm_num [hp, hq]

private theorem union_four (a b c d : Prop) :
    indic (a ∨ b ∨ c ∨ d) ≤ indic a + indic b + indic c + indic d := by
  simp only [add_assoc]
  exact (union_pair a (b ∨ c ∨ d)).trans (add_le_add le_rfl
    ((union_pair b (c ∨ d)).trans (add_le_add le_rfl (union_pair c d))))

/-- Uniform estimate for the four exceptions and the two-sided tail.
    The line and vertex sums have already been paid for by the event bounds. -/
theorem p0_tail_add_exceptions_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ t < R₀ n, t + 1 < R₀ n →
      2 * (n : ℝ) ^ (-25 : ℝ) +
        expectationFrom (sc₀ n) (fun s => if p0Exceptions n t s then (1 : ℝ) else 0)
          (t + 1) 0 initial ≤ C * (n : ℝ) ^ (-20 : ℝ) := by
  obtain ⟨C₂, hC₂, hexG2⟩ := qlongExG2_prob_le
  obtain ⟨Cₗ, hCₗ, hexLine⟩ := qlongExLine_prob_le
  obtain ⟨Cₐ, hCₐ, hexAct⟩ := qlongExAct_prob_le
  let C := 2 + 2 * C₂ + 2 * Cₗ + 2 * Cₐ + 2
  refine ⟨C, by dsimp [C]; linarith, ?_⟩
  have hround := eventually_round_sum_power_tendsto_zero (C := 1) (A := 1)
    zero_le_one (by norm_num [eta0])
  filter_upwards [hround.eventually_le_const zero_lt_one, eventually_ge_atTop (1 : ℕ),
    certifiedSchedule_setup cutoff0 eta0, hexG2, hexLine, hexAct, qlongEx3_prob_le]
    with n hround_n hn1 hsetup hG2_n hLine_n hAct_n h3_n
  obtain ⟨_, _, hinc, hshort⟩ := hsetup
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  have hR_le : (R₀ n : ℝ) ≤ n := by
    rw [one_mul, Real.rpow_neg hn_pos.le, Real.rpow_one, ← div_eq_mul_inv] at hround_n
    simpa only [one_mul] using (div_le_iff₀ hn_pos).mp hround_n
  intro t ht hq
  let eG : State → ℝ := fun s => if qlongExG2 n t (t + 1) (t + 1) s then 1 else 0
  let eL : State → ℝ := fun s => if qlongExLine n t (t + 1) (t + 1) s then 1 else 0
  let eA : State → ℝ := fun s => if qlongExAct n t (t + 1) (t + 1) s then 1 else 0
  let e3 : State → ℝ := fun s => if qlongEx3 n t (t + 1) (t + 1) s then 1 else 0
  let E := fun f => expectationFrom (sc₀ n) f (t + 1) 0 initial
  have he : E (fun s => if p0Exceptions n t s then 1 else 0) ≤
      E eG + E eL + E eA + E e3 := by
    have hpt (s : State) : (if p0Exceptions n t s then (1 : ℝ) else 0) ≤
        eG s + eL s + eA s + e3 s :=
      union_four (qlongExG2 n t (t+1) (t+1) s) (qlongExLine n t (t+1) (t+1) s)
        (qlongExAct n t (t+1) (t+1) s) (qlongEx3 n t (t+1) (t+1) s)
    have h := expectationFrom_le_of_le (sc₀ n) _ _ (t + 1) 0 initial
      (fun r _ _ => hinc r) (fun r _ _ => hshort r) (fun _ => zero_le_one) hpt
    simpa only [E, SubPoissonMomentClosures.expectationFrom_add] using h
  have hscale (K A D : ℝ) (hD : 0 ≤ D) (hK : 1 + K + A ≤ -20) :
      (R₀ n : ℝ) * (n : ℝ) ^ K * (D * (n : ℝ) ^ A) ≤ D * (n : ℝ) ^ (-20 : ℝ) := by
    calc
      _ ≤ (n : ℝ) * (n : ℝ) ^ K * (D * (n : ℝ) ^ A) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hR_le (Real.rpow_nonneg hn_pos.le _))
          (mul_nonneg hD (Real.rpow_nonneg hn_pos.le _))
      _ = D * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ K * (n : ℝ) ^ A) := by rw [Real.rpow_one]; ring
      _ ≤ _ := by
        rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnR hK) hD
  have hc4 : ((g2Checks n).card : ℝ) = (n : ℝ) ^ (4 : ℝ) := by
    rw [g2Checks_card_eq, Nat.cast_pow]
    exact (Real.rpow_natCast _ 4).symm
  have hG := hG2_n t ht (t+1) (t+1) le_rfl le_rfl hq hq
  have hL := hLine_n t ht (t+1) (t+1) le_rfl le_rfl hq hq
  have hA := hAct_n t ht (t+1) (t+1) le_rfl le_rfl hq hq
  have h3 := h3_n t ht (t+1) (t+1) le_rfl le_rfl hq hq
  rw [hc4] at hG hL
  have hsq : (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ (2 : ℕ) := Real.rpow_natCast _ _
  rw [← hsq] at hA h3
  have hG' := mul_le_mul_of_nonneg_left (hscale 4 (-25) C₂ hC₂ (by norm_num)) zero_le_two
  have hL' := mul_le_mul_of_nonneg_left (hscale 4 (-25) Cₗ hCₗ (by norm_num)) zero_le_two
  have hA' := mul_le_mul_of_nonneg_left (hscale 2 (-28) Cₐ hCₐ (by norm_num)) zero_le_two
  have h3' := mul_le_mul_of_nonneg_left (hscale 2 (-30) 1 zero_le_one (by norm_num)) zero_le_two
  have htail_pow : (n : ℝ) ^ (-25 : ℝ) ≤ (n : ℝ) ^ (-20 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)
  have htail := mul_le_mul_of_nonneg_left htail_pow (by norm_num : (0 : ℝ) ≤ 2)
  change E eG ≤ _ at hG
  change E eL ≤ _ at hL
  change E eA ≤ _ at hA
  change E e3 ≤ _ at h3
  refine (add_le_add htail (he.trans (add_le_add (add_le_add (add_le_add hG hL) hA) h3))).trans ?_
  dsimp only [C]
  linarith only [hG', hL', hA', h3']

/-- Stop before charging a terminal empty rectangle. -/
theorem p0Count_terminal_mass_eq_zero (n t : ℕ) (hq : R₀ n ≤ t + 1) :
    stoppedFailureMass (sc₀ n) (P n) (p0Count n) t = 0 := by
  unfold stoppedFailureMass
  have hzero : (fun out : State =>
      if GoodPrefix (sc₀ n) (P n) t out ∧ ¬p0Count n (t + 1) out then (1 : ℝ) else 0) =
      (fun _ => (0 : ℝ)) := by
    funext out
    exact ite_eq_right (fun h => h.2 (p0Count_of_rounds_le n (t+1) hq out))
  rw [hzero]
  simpa using SubPoissonMomentClosures.expectationFrom_const_mul (sc₀ n) 0
    (fun _ => (1 : ℝ)) (t + 1) 0 initial

/-- Precise interface from the stopped-path module, with no geometry input. -/
def P0PathEstimate : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ t < R₀ n, t + 1 < R₀ n →
    stoppedFailureMass (sc₀ n) (P n) (p0Count n) t ≤
      2 * (n : ℝ) ^ (-25 : ℝ) +
        expectationFrom (sc₀ n) (fun s => if p0Exceptions n t s then (1 : ℝ) else 0)
          (t + 1) 0 initial

noncomputable def bP0Count (n : ℕ) : ℝ := (R₀ n : ℝ) * (n : ℝ) ^ (-19 : ℝ)

theorem bP0Count_tendsto_zero : Tendsto bP0Count atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => (certifiedRounds eta0 n : ℝ) * (n : ℝ) ^ (-19 : ℝ)) atTop (𝓝 0)
  simpa only [one_mul] using
    eventually_round_sum_power_tendsto_zero (C := 1) (A := 19) zero_le_one (by norm_num [eta0])

theorem p0Count_stoppedFailureMass_sum_le_of_path (hp : P0PathEstimate) :
    ∀ᶠ n : ℕ in atTop,
      (∑ t ∈ Finset.range (R₀ n), stoppedFailureMass (sc₀ n) (P n) (p0Count n) t) ≤
        bP0Count n := by
  obtain ⟨C, _, hbound⟩ := p0_tail_add_exceptions_le
  unfold P0PathEstimate at hp
  filter_upwards [hp, hbound, eventually_ge_atTop (1 : ℕ), eventually_ge_atTop (Nat.ceil C)]
    with n hpath hex hn1 hnC
  have hn : (0 : ℝ) < n := by exact_mod_cast hn1
  have hc : C ≤ (n : ℝ) := (Nat.le_ceil C).trans (by exact_mod_cast hnC)
  have hscale : C * (n : ℝ) ^ (-20 : ℝ) ≤ (n : ℝ) ^ (-19 : ℝ) := by
    calc
      _ ≤ (n : ℝ) * (n : ℝ) ^ (-20 : ℝ) :=
        mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hn.le _)
      _ = (n : ℝ) ^ (-19 : ℝ) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn]; norm_num
  calc
    _ ≤ ∑ _t ∈ Finset.range (R₀ n), (n : ℝ) ^ (-19 : ℝ) := by
      refine Finset.sum_le_sum fun t ht => ?_
      have htR := Finset.mem_range.mp ht
      rcases lt_or_ge (t + 1) (R₀ n) with hq | hq
      · exact (hpath t htR hq).trans ((hex t htR hq).trans hscale)
      · rw [p0Count_terminal_mass_eq_zero n t hq]
        exact Real.rpow_nonneg hn.le _
    _ = bP0Count n := by simp [bP0Count]

theorem p0_componentMass_sum_le_count_add_g4_of_path (hp : P0PathEstimate) :
    ∀ᶠ n : ℕ in atTop,
      (∑ t ∈ Finset.range (R₀ n), componentMass compSet (compPred n) n t Comp.p0) ≤
        bP0Count n + ∑ t ∈ Finset.range (R₀ n), componentMass compSet (compPred n) n t Comp.g4 := by
  filter_upwards [p0_componentMass_le_p0Count_add_g4,
    p0Count_stoppedFailureMass_sum_le_of_path hp] with n hstep hcount
  calc
    _ ≤ ∑ t ∈ Finset.range (R₀ n),
        (stoppedFailureMass (sc₀ n) (P n) (p0Count n) t +
          componentMass compSet (compPred n) n t Comp.g4) :=
      Finset.sum_le_sum fun t _ => hstep t
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      exact add_le_add hcount le_rfl

noncomputable def bP0 (n : ℕ) : ℝ := bP0Count n + bG4 n

theorem bP0_tendsto_zero : Tendsto bP0 atTop (𝓝 0) := by
  change Tendsto (fun n => bP0Count n + bG4 n) atTop (𝓝 0)
  simpa only [add_zero] using bP0Count_tendsto_zero.add bG4_tendsto_zero

theorem p0_componentMass_sum_le_of_path (hp : P0PathEstimate)
    (hBounds : CertificateConcretePrefixAlpha.SourceWavefrontBounds) :
    ∀ᶠ n : ℕ in atTop,
      (∑ t ∈ Finset.range (R₀ n), componentMass compSet (compPred n) n t Comp.p0) ≤ bP0 n := by
  filter_upwards [p0_componentMass_sum_le_count_add_g4_of_path hp,
    g4_componentMass_sum_le hBounds] with n hred h4
  exact hred.trans (add_le_add le_rfl h4)

end NibbleP0Assembly

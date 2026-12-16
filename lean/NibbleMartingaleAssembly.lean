import MultiRoundFreedman
import NibbleGammaSystem
import NibbleGlobalStop
import NibbleClosuresG2Conflict
import NibbleRawCountBridge
import NibblePlanBounds
import NibbleAsymptoticAssembly

/-! Sections 4.4–4.6 Martingale & Joint-Stopping Assembly:
1. Direct bridge from `MultiRoundFreedman.multi_round_lipschitz_extension_deviation_le`
   to `Schedule` round probabilities `roundProbs sc` and state transitions `transition sc`,
   plus projection equality `roundExpectation_augStep_state` back to `expectationFrom sc`.
2. Short-line harmonic drift & `phiProduct` expectation step bound combining
   `NibbleHarmonicStep.plan_step_relative_error` with `NibblePhiBounds.phiProduct_bounds`.
3. Joint stopping-time budget (`G1 ∧ G2 ∧ G3 ∧ G4`) via `NibbleGlobalStop` and
   unified asymptotic closure `nibble_eventually_target_of_round_budgets` feeding into
   `NibbleAsymptoticAssembly.eventually_target_of_estimates`. -/

open GridLineSupports RawNibbleProcess RawNibbleLaw
open MultiRoundFreedman NibbleGammaSystem NibbleGlobalStop
open NibbleClosuresG2Conflict NibbleRawCountBridge NibblePlanBounds
open NibbleClockWeights NibbleHarmonicStep NibblePhiBounds NibbleAsymptoticAssembly
open SubPoissonMomentClosures Bench.Tier1ODE NoThreeInLine.HarmonicLine
open Filter
open scoped BigOperators Topology Classical

namespace NibbleMartingaleAssembly

section FreedmanExpectationBridge

/-- Projecting a function of `st.st` from `augStep` under `roundProbs sc` recovers
`RawNibbleLaw.expectationFrom sc`. -/
theorem roundExpectation_augStep_state (sc : Schedule)
    (delta : ℕ → State → (sc.grid → Bool) → ℝ)
    (active : ℕ → State → Prop)
    (roundGood roundTight : ℕ → State → (sc.grid → Bool) → Prop)
    (M V : ℝ) (f : State → ℝ) (k r : ℕ) (st : AugState State) :
    MultiRoundFreedman.roundExpectation
        (fun t u => roundProbs sc t u.st)
        (augStep (roundProbs sc) (transition sc) delta active roundGood roundTight M V)
        (fun out => f out.st) k r st =
      expectationFrom sc f k r st.st := by
  induction k generalizing r st with
  | zero =>
    rfl
  | succ k ih =>
    unfold MultiRoundFreedman.roundExpectation expectationFrom
    refine Finset.sum_congr rfl fun bits _ => ?_
    rw [← roundLaw_eq_law]
    have hst :
        (augStep (roundProbs sc) (transition sc) delta active roundGood roundTight M V r st bits).st =
          transition sc r st.st bits := by
      rw [augStep]
      split_ifs <;> rfl
    rw [ih (r + 1) _, hst]

/-- Multi-round Lemma 4.0 instantiated directly on `(roundProbs sc, transition sc)`. -/
theorem nibble_martingale_deviation_le (sc : Schedule) (R : ℕ)
    (hinc : ∀ r < R, 0 ≤ sc.increment r)
    (hshort : ∀ r < R, ∀ v, 0 ≤ sc.shortSurvival r v)
    (hlong : ∀ r < R, ∀ s : State, ∀ v, 0 ≤ s.longSurvival v)
    (delta : ℕ → State → (sc.grid → Bool) → ℝ)
    (active : ℕ → State → Prop)
    (roundGood roundTight : ℕ → State → (sc.grid → Bool) → Prop)
    (hgood_ne : ∀ r < R, ∀ s, active r s → ∃ a, roundGood r s a)
    (htight_sub : ∀ r < R, ∀ s x, active r s → roundTight r s x → roundGood r s x)
    (M F V threshold ε_round : ℝ) (ε_fail : ℕ → ℝ)
    (hM : 0 < M) (hF : 0 ≤ F) (hV : 0 < V) (hε_nn : 0 ≤ ε_round)
    (hF_bound : ∀ r < R, ∀ s x, active r s → |delta r s x| ≤ F)
    (hgood_Lip : ∀ r < R, ∀ s, active r s →
      ∀ x y, roundGood r s x → roundGood r s y →
        |delta r s x - delta r s y| ≤ M * (hammingDist x y : ℝ))
    (hbad_round : ∀ r < R, ∀ s, active r s →
      (∑ x ∈ Finset.univ.filter (fun x => ¬ roundTight r s x), roundLaw sc r s x) ≤ ε_round)
    (hbad_fail : ∀ r < R, ∀ s,
      (∑ x ∈ Finset.univ.filter (fun x => active r s ∧ ¬ roundTight r s x),
        roundLaw sc r s x) ≤ ε_fail r)
    (hthreshold : (R : ℝ) * (ε_round * (2 * F + (Fintype.card sc.grid : ℝ) * M)) < threshold)
    (s₀ : State) :
    let augProbs : ℕ → AugState State → sc.grid → ℝ := fun r st => roundProbs sc r st.st
    let augSt := augStep (roundProbs sc) (transition sc) delta active roundGood roundTight M V
    let threshold' := threshold - (R : ℝ) * (ε_round * (2 * F + (Fintype.card sc.grid : ℝ) * M))
    MultiRoundFreedman.roundExpectation augProbs augSt
        (fun out => if threshold ≤ |out.rawAcc| then (1 : ℝ) else 0)
        R 0 ⟨s₀, 0, 0, 0, false⟩ ≤
      (∑ r ∈ Finset.range R, ε_fail r) +
        2 * Real.exp (-(min (threshold' ^ 2 / V) (threshold' / M)) / 4) := by
  refine multi_round_lipschitz_extension_deviation_le (roundProbs sc) (transition sc) R
    (fun r hr s i => roundProbs_nonneg sc r s (hinc r hr) (hshort r hr) (hlong r hr s) i)
    (fun r hr s i => roundProbs_le_one sc r s i)
    delta active roundGood roundTight hgood_ne htight_sub
    M F V threshold ε_round ε_fail hM hF hV hε_nn
    hF_bound hgood_Lip
    (fun r hr s hact => by
      simpa only [roundLaw_eq_law] using hbad_round r hr s hact)
    (fun r hr s => by
      simpa only [roundLaw_eq_law] using hbad_fail r hr s)
    hthreshold s₀

end FreedmanExpectationBridge

section HarmonicAndPhiMartingale

/-- Single short-direction compensated harmonic relative error packaged with `harmonic_bounds`
into an explicit additive step error `≤ (1 + U) * Real.exp U * (2 * m^2 + (2 + (v - u)) * (delta + dload^2 / c^3))`. -/
theorem short_direction_harmonic_step_abs_error
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (plan : Plan) (x d : Point) (t horizonRound : ℕ)
    (p : ι → Set.Icc (0 : ℝ) 1) (C : Finset ι) (s : ℕ) (hs : s < 2)
    {c U delta : ℝ} (hc : 0 < c) (ht : t + 1 ≤ horizonRound)
    (hinc : ∀ j < horizonRound, 0 ≤ plan.increment j)
    (hgap : load plan x d horizonRound ≤ 2 - 2 * c)
    (hU : clock (load plan x d horizonRound) ≤ U)
    (hdelta : |∑ z ∈ C, (p z : ℝ) -
        (plan.increment t * ((lineVertices (plan.grid ∩ plan.rectangle t) x d).card : ℝ) /
          plan.side) / psi (clock (load plan x d t))| ≤ delta) :
    let u := clock (load plan x d t)
    let v := clock (load plan x d (t + 1))
    let horizon := clock (load plan x d horizonRound)
    let m := ∑ z ∈ C, (p z : ℝ)
    let dload := plan.increment t *
      ((lineVertices (plan.grid ∩ plan.rectangle t) x d).card : ℝ) / plan.side
    |(∑ ω : ι → Bool, PrefixBernoulli.law (fun z => (p z : ℝ)) ω *
        (NoThreeInLine.HarmonicLine.harmonic (s + hits C ω) v horizon * (psi u / psi v))) -
      NoThreeInLine.HarmonicLine.harmonic s u horizon| ≤
      (1 + U) * Real.exp U * (2 * m ^ 2 + (2 + (v - u)) * (delta + dload ^ 2 / c ^ 3)) := by
  intro u v horizon m dload
  have hrel := plan_step_relative_error plan x d t horizonRound p C s hs hc ht hinc hgap hU hdelta
  have hm0 : 0 ≤ load plan x d t :=
    load_nonneg plan x d t (fun j hj => hinc j (hj.trans_le (Nat.le_trans (Nat.le_succ t) ht)))
  have hm_mono : load plan x d t ≤ load plan x d horizonRound := by
    unfold load
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.le_trans (Nat.le_succ t) ht)) fun j hj _ =>
        div_nonneg (mul_nonneg (hinc j (Finset.mem_range.mp hj)) (Nat.cast_nonneg _))
          (Nat.cast_nonneg _)
  have hlt2 : load plan x d horizonRound < 2 := hgap.trans_lt (by linarith)
  have hu0 : 0 ≤ u := clock_nonneg _
  have huh : u ≤ horizon := clock_mono hm0 hm_mono hlt2
  have hhar_le : NoThreeInLine.HarmonicLine.harmonic s u horizon ≤ 1 + U :=
    (harmonic_bounds hs hu0 huh hU).2
  have hm_le : load plan x d t ≤ load plan x d (t + 1) := by
    unfold load
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ t)) fun j hj _ =>
      div_nonneg (mul_nonneg (hinc j ((Finset.mem_range.mp hj).trans_le ht)) (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)
  have hlt1 : load plan x d (t + 1) < 2 := by
    have h1 : load plan x d (t + 1) ≤ load plan x d horizonRound := by
      unfold load
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ht) fun j hj _ =>
        div_nonneg (mul_nonneg (hinc j (Finset.mem_range.mp hj)) (Nat.cast_nonneg _))
          (Nat.cast_nonneg _)
    exact h1.trans_lt hlt2
  have huv : u ≤ v := clock_mono hm0 hm_le hlt1
  have hv_u : 0 ≤ v - u := sub_nonneg.mpr huv
  have hdelta_nn : 0 ≤ delta := (abs_nonneg _).trans hdelta
  have hfactor_nn :
      0 ≤ Real.exp U * (2 * m ^ 2 + (2 + (v - u)) * (delta + dload ^ 2 / c ^ 3)) := by
    have hdiv_nn : 0 ≤ dload ^ 2 / c ^ 3 := div_nonneg (sq_nonneg _) (pow_nonneg hc.le 3)
    positivity
  refine hrel.trans ?_
  calc
    NoThreeInLine.HarmonicLine.harmonic s u horizon *
        (Real.exp U * (2 * m ^ 2 + (2 + (v - u)) * (delta + dload ^ 2 / c ^ 3)))
        ≤ (1 + U) * (Real.exp U * (2 * m ^ 2 + (2 + (v - u)) * (delta + dload ^ 2 / c ^ 3))) :=
      mul_le_mul_of_nonneg_right hhar_le hfactor_nn
    _ = (1 + U) * Real.exp U * (2 * m ^ 2 + (2 + (v - u)) * (delta + dload ^ 2 / c ^ 3)) := by
      ring

end HarmonicAndPhiMartingale

section JointStoppingAndAsymptoticAssembly

/-- Finite-round `NibbleGlobalStop.budget` equals the range sum `∑ t ∈ Finset.range R, failure t`. -/
theorem budget_zero_eq_sum_range (failure : ℕ → ℝ) (R : ℕ) :
    budget failure R 0 = ∑ t ∈ Finset.range R, failure t := by
  have hgen : ∀ n t : ℕ, budget failure n t = ∑ j ∈ Finset.range n, failure (t + j) := by
    intro n
    induction n with
    | zero =>
      intro t
      simp [budget]
    | succ n ih =>
      intro t
      rw [budget, ih (t + 1), Finset.sum_range_succ']
      simp only [add_zero]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      ring_nf
  simpa using hgen R 0

/-- Joint stopping-time survival probability lower bound for `G1 ∧ G2 ∧ G3 ∧ G4`
from conditional one-round failure probabilities on reachable good states. -/
theorem joint_good_survival_ge (sc : Schedule)
    (G1 G2 G3 G4 : ℕ → State → Prop)
    (ε1 ε2 ε3 ε4 : ℕ → ℝ)
    (hε1 : ∀ t, 0 ≤ ε1 t) (hε2 : ∀ t, 0 ≤ ε2 t)
    (hε3 : ∀ t, 0 ≤ ε3 t) (hε4 : ∀ t, 0 ≤ ε4 t)
    (hinc : ∀ t, 0 ≤ sc.increment t) (hshort : ∀ t v, 0 ≤ sc.shortSurvival t v)
    (R : ℕ)
    (hgood0 : G1 0 initial ∧ G2 0 initial ∧ G3 0 initial ∧ G4 0 initial)
    (hG1 : ∀ t < R, ∀ s, Reachable sc t 0 initial s →
      (G1 t s ∧ G2 t s ∧ G3 t s ∧ G4 t s) →
      (∑ bits : sc.grid → Bool, roundLaw sc t s bits *
        (if G1 (t + 1) (transition sc t s bits) then (0 : ℝ) else 1)) ≤ ε1 t)
    (hG2 : ∀ t < R, ∀ s, Reachable sc t 0 initial s →
      (G1 t s ∧ G2 t s ∧ G3 t s ∧ G4 t s) →
      (∑ bits : sc.grid → Bool, roundLaw sc t s bits *
        (if G2 (t + 1) (transition sc t s bits) then (0 : ℝ) else 1)) ≤ ε2 t)
    (hG3 : ∀ t < R, ∀ s, Reachable sc t 0 initial s →
      (G1 t s ∧ G2 t s ∧ G3 t s ∧ G4 t s) →
      (∑ bits : sc.grid → Bool, roundLaw sc t s bits *
        (if G3 (t + 1) (transition sc t s bits) then (0 : ℝ) else 1)) ≤ ε3 t)
    (hG4 : ∀ t < R, ∀ s, Reachable sc t 0 initial s →
      (G1 t s ∧ G2 t s ∧ G3 t s ∧ G4 t s) →
      (∑ bits : sc.grid → Bool, roundLaw sc t s bits *
        (if G4 (t + 1) (transition sc t s bits) then (0 : ℝ) else 1)) ≤ ε4 t) :
    let jointGood : ℕ → State → Prop := fun t s => G1 t s ∧ G2 t s ∧ G3 t s ∧ G4 t s
    1 - ∑ t ∈ Finset.range R, (ε1 t + ε2 t + ε3 t + ε4 t) ≤
      expectationFrom sc (fun out => if jointGood R out then (1 : ℝ) else 0) R 0 initial := by
  intro jointGood
  let goodTrunc : ℕ → State → Prop := fun t s => t ≤ R → jointGood t s
  let failure : ℕ → ℝ := fun t => if t < R then ε1 t + ε2 t + ε3 t + ε4 t else 0
  have hε : ∀ t, 0 ≤ failure t := by
    intro t
    dsimp [failure]
    split_ifs
    · exact add_nonneg (add_nonneg (add_nonneg (hε1 t) (hε2 t)) (hε3 t)) (hε4 t)
    · exact le_rfl
  have hstep : ∀ t s, Reachable sc t 0 initial s → goodTrunc t s →
      (∑ bits : sc.grid → Bool, roundLaw sc t s bits *
        (if goodTrunc (t + 1) (transition sc t s bits) then (0 : ℝ) else 1)) ≤ failure t := by
    intro t s hreach hgood_t
    by_cases htR : t < R
    · have hgood : jointGood t s := hgood_t htR.le
      have hpoint : ∀ bits : sc.grid → Bool,
          (if goodTrunc (t + 1) (transition sc t s bits) then (0 : ℝ) else 1) ≤
            (if G1 (t + 1) (transition sc t s bits) then (0 : ℝ) else 1) +
            (if G2 (t + 1) (transition sc t s bits) then (0 : ℝ) else 1) +
            (if G3 (t + 1) (transition sc t s bits) then (0 : ℝ) else 1) +
            (if G4 (t + 1) (transition sc t s bits) then (0 : ℝ) else 1) := by
        intro bits
        by_cases hgt : goodTrunc (t + 1) (transition sc t s bits)
        · simp only [hgt, ↓reduceIte]
          split_ifs <;> norm_num
        · have hnot : ¬ jointGood (t + 1) (transition sc t s bits) := fun h => hgt (fun _ => h)
          simp only [hgt, ↓reduceIte]
          rcases not_and_or.mp hnot with h1 | h234
          · simp only [h1, ↓reduceIte]; split_ifs <;> norm_num
          · rcases not_and_or.mp h234 with h2 | h34
            · simp only [h2, ↓reduceIte]; split_ifs <;> norm_num
            · rcases not_and_or.mp h34 with h3 | h4
              · simp only [h3, ↓reduceIte]; split_ifs <;> norm_num
              · simp only [h4, ↓reduceIte]; split_ifs <;> norm_num
      have hlong_s := reachable_longSurvival_nonneg sc t 0 initial s hreach (fun _ => zero_le_one)
      have hsum_le :
          (∑ bits : sc.grid → Bool, roundLaw sc t s bits *
            (if goodTrunc (t + 1) (transition sc t s bits) then (0 : ℝ) else 1)) ≤
            (∑ bits : sc.grid → Bool, roundLaw sc t s bits *
              (if G1 (t + 1) (transition sc t s bits) then (0 : ℝ) else 1)) +
            (∑ bits : sc.grid → Bool, roundLaw sc t s bits *
              (if G2 (t + 1) (transition sc t s bits) then (0 : ℝ) else 1)) +
            (∑ bits : sc.grid → Bool, roundLaw sc t s bits *
              (if G3 (t + 1) (transition sc t s bits) then (0 : ℝ) else 1)) +
            (∑ bits : sc.grid → Bool, roundLaw sc t s bits *
              (if G4 (t + 1) (transition sc t s bits) then (0 : ℝ) else 1)) := by
        calc
          _ ≤ ∑ bits : sc.grid → Bool, roundLaw sc t s bits *
                ((if G1 (t + 1) (transition sc t s bits) then (0 : ℝ) else 1) +
                 (if G2 (t + 1) (transition sc t s bits) then (0 : ℝ) else 1) +
                 (if G3 (t + 1) (transition sc t s bits) then (0 : ℝ) else 1) +
                 (if G4 (t + 1) (transition sc t s bits) then (0 : ℝ) else 1)) := by
              refine Finset.sum_le_sum fun bits _ => ?_
              exact mul_le_mul_of_nonneg_left (hpoint bits)
                (roundLaw_nonneg sc t s bits (hinc t) (hshort t) hlong_s)
          _ = _ := by
              simp_rw [mul_add, Finset.sum_add_distrib]
      have hf_eq : failure t = ε1 t + ε2 t + ε3 t + ε4 t := by simp [failure, htR]
      rw [hf_eq]
      exact hsum_le.trans (add_le_add (add_le_add (add_le_add
        (hG1 t htR s hreach hgood) (hG2 t htR s hreach hgood))
        (hG3 t htR s hreach hgood)) (hG4 t htR s hreach hgood))
    · have hnot : ¬ t + 1 ≤ R := by omega
      have hzero : ∀ bits : sc.grid → Bool,
          (if goodTrunc (t + 1) (transition sc t s bits) then (0 : ℝ) else 1) = 0 := by
        intro bits
        simp [goodTrunc, hnot]
      have hf_eq : failure t = 0 := by simp [failure, htR]
      simp [hzero, hf_eq]
  have hbase := initial_terminal_good_ge_one_sub_budget sc goodTrunc failure hε hinc hshort
    (fun t s hr hg => by convert hstep t s hr hg) R (fun _ => hgood0)
  have hbud : budget failure R 0 = ∑ t ∈ Finset.range R, (ε1 t + ε2 t + ε3 t + ε4 t) := by
    rw [budget_zero_eq_sum_range]
    refine Finset.sum_congr rfl fun t ht => ?_
    simp [failure, Finset.mem_range.mp ht]
  have hexp_eq :
      expectationFrom sc (fun out => if goodTrunc R out then (1 : ℝ) else 0) R 0 initial =
        expectationFrom sc (fun out => if jointGood R out then (1 : ℝ) else 0) R 0 initial := by
    congr 1
    funext out
    simp [goodTrunc]
  rw [← hexp_eq, ← hbud]
  convert hbase

/-- Unified §4.6 asymptotic closure from per-round G1–G4 failure budgets, raw count
lower bound on `G1 ∧ G2 ∧ G3 ∧ G4`, and per-round conflict deletion bounds. -/
theorem nibble_eventually_target_of_round_budgets
    (sc : ℕ → Schedule) (rounds : ℕ → ℕ)
    (G1 G2 G3 G4 : ℕ → ℕ → State → Prop)
    (ε1 ε2 ε3 ε4 stepCap : ℕ → ℕ → ℝ)
    (δraw : ℕ → ℝ)
    (hBadLimit : Tendsto (fun n => ∑ t ∈ Finset.range (rounds n),
        (ε1 n t + ε2 n t + ε3 n t + ε4 n t)) atTop (𝓝 0))
    (hRawLimit : Tendsto δraw atTop (𝓝 0))
    (hDeleteLimit : Tendsto (fun n => (∑ t ∈ Finset.range (rounds n), stepCap n t) / n)
        atTop (𝓝 0))
    (hSetup : ∀ᶠ n in atTop,
      (sc n).side = n ∧ (sc n).grid = RawNibbleTarget.grid n ∧
      (∀ t, 0 ≤ (sc n).increment t) ∧ (∀ t v, 0 ≤ (sc n).shortSurvival t v))
    (hBudgets : ∀ᶠ n in atTop,
      (∀ t, 0 ≤ ε1 n t) ∧ (∀ t, 0 ≤ ε2 n t) ∧
      (∀ t, 0 ≤ ε3 n t) ∧ (∀ t, 0 ≤ ε4 n t) ∧ (∀ t, 0 ≤ stepCap n t) ∧
      (G1 n 0 initial ∧ G2 n 0 initial ∧ G3 n 0 initial ∧ G4 n 0 initial) ∧
      (∀ t s bits,
        (G1 n (t + 1) (transition (sc n) t s bits) ∧
         G2 n (t + 1) (transition (sc n) t s bits) ∧
         G3 n (t + 1) (transition (sc n) t s bits) ∧
         G4 n (t + 1) (transition (sc n) t s bits)) →
        (G1 n t s ∧ G2 n t s ∧ G3 n t s ∧ G4 n t s)) ∧
      (∀ t < rounds n, ∀ s, Reachable (sc n) t 0 initial s →
        (G1 n t s ∧ G2 n t s ∧ G3 n t s ∧ G4 n t s) →
        (∑ bits : (sc n).grid → Bool, roundLaw (sc n) t s bits *
          (if G1 n (t + 1) (transition (sc n) t s bits) then (0 : ℝ) else 1)) ≤ ε1 n t) ∧
      (∀ t < rounds n, ∀ s, Reachable (sc n) t 0 initial s →
        (G1 n t s ∧ G2 n t s ∧ G3 n t s ∧ G4 n t s) →
        (∑ bits : (sc n).grid → Bool, roundLaw (sc n) t s bits *
          (if G2 n (t + 1) (transition (sc n) t s bits) then (0 : ℝ) else 1)) ≤ ε2 n t) ∧
      (∀ t < rounds n, ∀ s, Reachable (sc n) t 0 initial s →
        (G1 n t s ∧ G2 n t s ∧ G3 n t s ∧ G4 n t s) →
        (∑ bits : (sc n).grid → Bool, roundLaw (sc n) t s bits *
          (if G3 n (t + 1) (transition (sc n) t s bits) then (0 : ℝ) else 1)) ≤ ε3 n t) ∧
      (∀ t < rounds n, ∀ s, Reachable (sc n) t 0 initial s →
        (G1 n t s ∧ G2 n t s ∧ G3 n t s ∧ G4 n t s) →
        (∑ bits : (sc n).grid → Bool, roundLaw (sc n) t s bits *
          (if G4 n (t + 1) (transition (sc n) t s bits) then (0 : ℝ) else 1)) ≤ ε4 n t))
    (hRaw : ∀ᶠ n in atTop, ∀ out : State,
      (G1 n (rounds n) out ∧ G2 n (rounds n) out ∧
       G3 n (rounds n) out ∧ G4 n (rounds n) out) →
      (1 - δraw n) * (144193 / 96000 : ℝ) * n ≤ (out.raw.card : ℝ))
    (hDelStep : ∀ᶠ n in atTop, ∀ t s, Reachable (sc n) t 0 initial s →
      (G1 n t s ∧ G2 n t s ∧ G3 n t s ∧ G4 n t s) →
      (∑ bits : (sc n).grid → Bool, roundLaw (sc n) t s bits *
        (((transition (sc n) t s bits).raw \
          retained (transition (sc n) t s bits)).card : ℝ)) ≤
        ((s.raw \ retained s).card : ℝ) + stepCap n t) :
    ∀ᶠ n in atTop, GridDensityTarget.target n := by
  let jointGood : ℕ → ℕ → State → Prop := fun n t s =>
    G1 n t s ∧ G2 n t s ∧ G3 n t s ∧ G4 n t s
  refine eventually_target_of_estimates sc rounds (fun n out => jointGood n (rounds n) out)
    (fun n => ∑ t ∈ Finset.range (rounds n), (ε1 n t + ε2 n t + ε3 n t + ε4 n t))
    δraw
    (fun n => (∑ t ∈ Finset.range (rounds n), stepCap n t) / n)
    hBadLimit hRawLimit hDeleteLimit hSetup ?_ hRaw ?_
  · filter_upwards [hSetup, hBudgets] with n hn hb
    rcases hn with ⟨_, _, hinc, hshort⟩
    rcases hb with ⟨hε1, hε2, hε3, hε4, _, hgood0, _, hG1, hG2, hG3, hG4⟩
    convert joint_good_survival_ge (sc n) (G1 n) (G2 n) (G3 n) (G4 n)
      (ε1 n) (ε2 n) (ε3 n) (ε4 n) hε1 hε2 hε3 hε4 hinc hshort (rounds n)
      hgood0 hG1 hG2 hG3 hG4
  · filter_upwards [hSetup, hBudgets, hDelStep, eventually_gt_atTop (0 : ℕ)] with n hn hb hdel hn0
    rcases hn with ⟨_, _, hinc, hshort⟩
    rcases hb with ⟨_, _, _, _, hcap_nn, _, hmono, _, _, _, _⟩
    have hacc := accumulated_deleted_expectation_le (sc n) (jointGood n) hinc hshort hmono
      (stepCap n) hcap_nn (rounds n) (fun t _ s hr hg => hdel t s hr hg)
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn0
    refine hacc.trans_eq ?_
    field_simp [hn_pos.ne']

end JointStoppingAndAsymptoticAssembly

end NibbleMartingaleAssembly

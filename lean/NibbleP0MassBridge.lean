import NibbleCertifiedActiveCountClosure

/-! Unconditional decomposition of the first-failure mass of `Comp.p0` into:
    1. `p0Count`: the two-sided global rectangle compensated-count deviation
       `|hittingWeight sc t s (sc.rectangle t) - μ| ≤ errOf n * μ`, and
    2. `Comp.g4`: the exposure budgets on `activeVertices n t`, which together
       with `GoodPrefix` automatically imply the candidate compensator lower
       bound at round `t + 1` via `eventually_certified_compensator_lower`. -/

set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false
set_option maxHeartbeats 300000

open GridLineSupports RawNibbleProcess RawNibbleLaw NibbleGammaEventOne
open CertificateLeafPartition CertificateRectangleSchedule CertificateScheduleSetup
open NibblePlanBounds NibbleConcreteInstantiation NibbleConcreteG1G2G3G4Defs
open NibbleAggregateClosure NibbleAggregatePlanClosure NibbleReachableExpectation
open NibbleReplayHistory NibbleFirstFailureUnion NibbleCertifiedG4Active
open NibbleCertifiedG4MedClosure NibbleG4FirstFailure NibbleCertifiedActiveCountClosure
open SubPoissonMomentClosures Filter
open scoped BigOperators Classical Topology

namespace NibbleP0MassBridge

private noncomputable abbrev sc₀ (n : ℕ) : Schedule := certifiedSchedule cutoff0 eta0 n

private noncomputable abbrev R₀ (n : ℕ) : ℕ := certifiedRounds eta0 n

attribute [local irreducible] certifiedSchedule
attribute [local irreducible] orderedPieces fullLeaves StaticDensityCertificate.matrix
attribute [local irreducible] stages subdividedStages

/-- Two-sided global rectangle compensated-count predicate at `(n, t, s)`. -/
def p0Count (n t : ℕ) (s : State) : Prop :=
  let sc := sc₀ n
  let W := hittingWeight sc t s (sc.rectangle t)
  let μ := ((sc.rectangle t).card : ℝ) / (n : ℝ)
  |W - μ| ≤ errOf n * μ

/-- At or beyond `R₀ n`, the certified rectangle is empty, so `p0Count` holds trivially. -/
theorem p0Count_of_rounds_le (n q : ℕ) (hq : R₀ n ≤ q) (s : State) :
    p0Count n q s := by
  have hempty : (sc₀ n).rectangle q = ∅ :=
    certifiedSchedule_rectangle_eq_empty_of_rounds_le n q hq
  unfold p0Count
  dsimp only
  have hw0 : hittingWeight (sc₀ n) q s ((sc₀ n).rectangle q) = 0 := by
    rw [hempty]
    simp [hittingWeight, eligible]
  rw [hw0, hempty]
  simp

/-- Pointwise equivalence between `p0Count` and the two-sided inequalities in `activeCompensatedCount`. -/
theorem two_sided_of_p0Count {n t : ℕ} {s : State} (h : p0Count n t s) :
    let sc := sc₀ n
    let W := hittingWeight sc t s (sc.rectangle t)
    let μ := ((sc.rectangle t).card : ℝ) / (n : ℝ)
    (1 - errOf n) * μ ≤ W ∧ W ≤ (1 + errOf n) * μ := by
  unfold p0Count at h
  dsimp only at h ⊢
  obtain ⟨hlo, hhi⟩ := abs_sub_le_iff.mp h
  constructor <;> linarith

/-- Unconditional per-round first-failure reduction:
    `componentMass ... Comp.p0 ≤ stoppedFailureMass ... (p0Count n) t + componentMass ... Comp.g4`. -/
theorem p0_componentMass_le_p0Count_add_g4 :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ,
      componentMass compSet (compPred n) n t Comp.p0 ≤
        stoppedFailureMass (sc₀ n) (P n) (p0Count n) t +
        componentMass compSet (compPred n) n t Comp.g4 := by
  filter_upwards [eventually_certified_compensator_lower floorBound_nonneg,
    certifiedSchedule_setup cutoff0 eta0, eventually_ge_atTop (1 : ℕ)] with n hcomp_lo hsetup hn1
  obtain ⟨_, _, hinc, hshort⟩ := hsetup
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  intro t
  have hcomp_p0 : componentMass compSet (compPred n) n t Comp.p0 =
      stoppedFailureMass (sc₀ n) (P n) (P0 n) t := rfl
  have hcomp_g4 : componentMass compSet (compPred n) n t Comp.g4 =
      stoppedFailureMass (sc₀ n) (P n) (G4 n) t := rfl
  rw [hcomp_p0, hcomp_g4]
  unfold stoppedFailureMass
  rw [← SubPoissonMomentClosures.expectationFrom_add]
  apply expectationFrom_le_of_reachable (sc₀ n) _ _ (t + 1) 0 initial
    (fun j _ _ => hinc j) (fun j _ _ => hshort j) (fun _ => zero_le_one)
  intro out hreach
  by_cases hgp : GoodPrefix (sc₀ n) (P n) t out
  · by_cases hp0 : P0 n (t + 1) out
    · simp only [hgp, hp0, not_true_eq_false, and_false, ite_false]
      split_ifs <;> norm_num
    · rw [ite_eq_left ⟨hgp, hp0⟩]
      by_cases hcnt : p0Count n (t + 1) out
      · by_cases hg4 : G4 n (t + 1) out
        · exfalso
          apply hp0
          obtain ⟨hlo, hhi⟩ := two_sided_of_p0Count hcnt
          refine ⟨hlo, hhi, ?_⟩
          intro v hvC
          have hvR : v ∈ (sc₀ n).rectangle (t + 1) :=
            ((mem_candidates_iff (sc₀ n) (t + 1) out v).mp hvC).2.1
          have hvA : v ∈ activeVertices n (t + 1) :=
            rectangle_subset_activeVertices n (t + 1) hvR
          have hexp := hg4 v hvA
          have hPrev : ∀ j < t + 1, ∀ w ∈ candidates (sc₀ n) j (run (sc₀ n) (decode out) j),
              (n : ℝ) ^ (-((249 : ℝ) / 250) - eta0 / 10) ≤
                compensator (sc₀ n) j (run (sc₀ n) (decode out) j) w := by
            intro j hj w hw
            cases j with
            | zero => exact (activeCompensatedCount_initial n hnR).2.2 w hw
            | succ k =>
              exact compensator_lower_of_P (hgp k (by omega)) w hw
          have hz := hcomp_lo (t + 1) (decode out) v hPrev hexp.1 hexp.2
          rwa [reachable_replay (sc₀ n) (t + 1) out hreach] at hz
        · rw [ite_eq_right (fun h => h.2 hcnt), ite_eq_left ⟨hgp, hg4⟩, zero_add]
      · rw [ite_eq_left ⟨hgp, hcnt⟩]
        split_ifs <;> norm_num
  · simp only [hgp, false_and, ite_false, add_zero, le_rfl]

end NibbleP0MassBridge

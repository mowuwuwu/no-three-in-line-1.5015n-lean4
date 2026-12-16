import NibbleCertifiedG4Active
import NibbleAggregatePlanClosure
import NibbleFirstFailureUnion
import NibbleBitTail

open GridLineSupports RawNibbleProcess RawNibbleLaw Filter
open CertificateScheduleSetup NibbleConcreteInstantiation NibbleConcreteG1G2G3G4Defs
open NibbleCertifiedG4Active NibbleCertifiedG4Closure NibbleAggregateClosure NibbleReplayHistory
open NibbleReachableExpectation NibbleAggregatePlanClosure
open NibbleFirstFailureUnion
open scoped BigOperators Classical Topology

namespace NibbleG4FirstFailure

attribute [local irreducible] certifiedSchedule

def compensatorOK (n : ℕ) (sc : Schedule) (test : ℕ → State → Finset Point) (t : ℕ) (s : State) : Prop :=
  ∀ v ∈ test t s, (n : ℝ) ^ (-((249 : ℝ) / 250) - eta0 / 10) ≤ compensator sc t s v

def exposureOK (n : ℕ) (sc : Schedule) (floorBound : ℝ) (t : ℕ) (s : State) (v : Point) : Prop :=
  let st := run sc (decode s)
  (∑ j ∈ Finset.range t, ∑ w ∈ medBlockers sc j (st j) (aStar0 n) v,
    sampling sc j (st j) w) ≤ mediumExposureBound n floorBound ∧
  (∑ j ∈ Finset.range t, ∑ w ∈ longLongBlockers sc j (st j) (aStar0 n) v,
    sampling sc j (st j) w) ≤ longExposureBound n

private theorem compensator_history_of_goodPrefix (n t : ℕ) (out : State)
    (hn : (1 : ℝ) ≤ n) (P : ℕ → State → Prop)
    (hP : ∀ j s, 0 < j → P j s → ∀ w ∈ candidates (certifiedSchedule cutoff0 eta0 n) j s,
      (n : ℝ) ^ (-((249 : ℝ) / 250) - eta0 / 10) ≤
        compensator (certifiedSchedule cutoff0 eta0 n) j s w)
    (hg : GoodPrefix (certifiedSchedule cutoff0 eta0 n) P t out) :
    let sc := certifiedSchedule cutoff0 eta0 n
    ∀ j < t + 1, ∀ w ∈ candidates sc j (run sc (decode out) j),
      (n : ℝ) ^ (-((249 : ℝ) / 250) - eta0 / 10) ≤ compensator sc j (run sc (decode out) j) w := by
  intro sc j hj w hw
  cases j with
  | zero => exact (activeCompensatedCount_initial n hn).2.2 w hw
  | succ j => exact hP (j + 1) _ (Nat.succ_pos _) (hg j (by omega)) w hw

/-- The first failed compensator check is covered by the union of exposure
failures over the prescribed test vertices, under the common good prefix. -/
theorem eventually_first_compensator_failure_le_exposures
    (P : ℕ → ℕ → State → Prop) (test : ℕ → ℕ → State → Finset Point)
    {floorBound : ℝ} (hf : 0 ≤ floorBound)
    (hPredicate : ∀ᶠ n in atTop,
      let sc := certifiedSchedule cutoff0 eta0 n
      ∀ j s, 0 < j → P n j s → ∀ w ∈ candidates sc j s,
        (n : ℝ) ^ (-((249 : ℝ) / 250) - eta0 / 10) ≤ compensator sc j s w) :
    ∀ᶠ n in atTop,
      let sc := certifiedSchedule cutoff0 eta0 n
      ∀ t, stoppedFailureMass sc (P n) (compensatorOK n sc (test n)) t ≤
        expectationFrom sc (fun out =>
          if GoodPrefix sc (P n) t out ∧ ∃ v ∈ test n (t + 1) out,
            ¬ exposureOK n sc floorBound (t + 1) out v then 1 else 0) (t + 1) 0 initial := by
  filter_upwards [hPredicate, eventually_certified_compensator_lower hf,
    certifiedSchedule_setup cutoff0 eta0, eventually_ge_atTop (1 : ℕ)] with n hp hbound hs hn
  intro sc t
  unfold stoppedFailureMass
  apply expectationFrom_le_of_reachable sc _ _ (t + 1) 0 initial
    (fun j _ _ => hs.2.2.1 j) (fun j _ _ => hs.2.2.2 j) (fun _ => zero_le_one)
  intro out hr
  by_cases h : GoodPrefix sc (P n) t out ∧ ¬ compensatorOK n sc (test n) (t + 1) out
  · have hex : ∃ v ∈ test n (t + 1) out, ¬ exposureOK n sc floorBound (t + 1) out v := by
      by_contra hnone
      apply h.2
      intro v hv
      have he : exposureOK n sc floorBound (t + 1) out v := by
        by_contra hbad
        exact hnone ⟨v, hv, hbad⟩
      have hh := compensator_history_of_goodPrefix n t out (by exact_mod_cast hn) (P n) hp h.1
      have hz := hbound (t + 1) (decode out) v hh he.1 he.2
      rw [reachable_replay sc (t + 1) out hr] at hz
      exact hz
    rw [ite_eq_left h, ite_eq_left ⟨h.1, hex⟩]
  · rw [ite_eq_right h]
    split <;> norm_num

/-- A uniform finite set of test vertices allows the exposure event to
be bounded by the sum of the individual stopped tail probabilities. -/
theorem exposureFailure_le_sum (sc : Schedule) (P : ℕ → State → Prop) (n t : ℕ)
    (floorBound : ℝ) (test : State → Finset Point) (vertices : Finset Point)
    (hTest : ∀ st, test st ⊆ vertices)
    (hinc : ∀ j, 0 ≤ sc.increment j) (hshort : ∀ j v, 0 ≤ sc.shortSurvival j v) :
    expectationFrom sc (fun out => if GoodPrefix sc P t out ∧ ∃ v ∈ test out,
      ¬ exposureOK n sc floorBound (t + 1) out v then (1 : ℝ) else 0) (t + 1) 0 initial ≤
      ∑ v ∈ vertices, stoppedFailureMass sc P (fun q s => exposureOK n sc floorBound q s v) t := by
  refine le_trans ?_ (stoppedFailureMass_le_finset vertices P
    (fun v q s => exposureOK n sc floorBound q s v) sc t hinc hshort)
  unfold stoppedFailureMass
  apply expectationFrom_le_of_reachable sc _ _ (t + 1) 0 initial
    (fun j _ _ => hinc j) (fun j _ _ => hshort j) (fun _ => zero_le_one)
  intro out _
  split_ifs with hl hr
  · exact le_rfl
  · obtain ⟨hg, v, hv, hbad⟩ := hl
    exact False.elim (hr ⟨hg, fun hall => hbad (hall v (hTest out hv))⟩)
  · exact zero_le_one
  · exact le_rfl

/-- Apply the actual-law Freedman bound to a first-failure event. Paths on
which the within-round stop activates can be charged to `exception`. -/
theorem stoppedFailureMass_le_freedman_add (sc : Schedule) {k : ℕ}
    (order : Fin k ≃ sc.grid) (hk : 0 < k)
    (active : ℕ → NibbleBitExposure.ExposureState sc → Bool)
    (score : ℕ → State → (sc.grid → Bool) → ℝ) (P Q : ℕ → State → Prop)
    (exception : State → Prop)
    (hinc : ∀ r, 0 ≤ sc.increment r) (hshort : ∀ r v, 0 ≤ sc.shortSurvival r v)
    (t : ℕ) (M V boundary : ℝ) (hM : 0 < M) (hV : 0 < V) (hb : 0 < boundary)
    (hflip : ∀ r s i x, |score r s (Function.update x i true) -
      score r s (Function.update x i false)| ≤ M)
    (hpath : ∀ out, NibbleBitRoundLaw.bitReachable sc order hk active score (k * (t + 1)) 0
        (NibbleBitExposure.initialExposure sc) out →
      GoodPrefix sc P t out.state → ¬ Q (t + 1) out.state → ¬ exception out.state →
      boundary ≤ |out.value| ∧ out.variation ≤ V) :
    stoppedFailureMass sc P Q t ≤
      2 * Real.exp (-(min (boundary ^ 2 / V) (boundary / M)) / 4) +
      expectationFrom sc (fun out => if exception out then 1 else 0) (t + 1) 0 initial := by
  classical
  let event := fun out => (GoodPrefix sc P t out ∧ ¬ Q (t + 1) out) ∧ ¬ exception out
  have htail := NibbleBitTail.terminal_tail_le sc order hk active score hinc hshort (t + 1)
    M V boundary hM hV hb hflip event (fun out hr he => hpath out hr he.1.1 he.1.2 he.2)
  refine le_trans ?_ (add_le_add htail (le_refl _))
  unfold stoppedFailureMass
  rw [← expectationFrom_add]
  apply expectationFrom_le_of_reachable sc _ _ (t + 1) 0 initial
    (fun j _ _ => hinc j) (fun j _ _ => hshort j) (fun _ => zero_le_one)
  intro out _
  by_cases hf : GoodPrefix sc P t out ∧ ¬ Q (t + 1) out <;>
    by_cases he : exception out <;> simp [event, hf, he]

end NibbleG4FirstFailure

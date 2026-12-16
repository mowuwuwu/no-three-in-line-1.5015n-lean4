import NibbleRawStepClosure

/-! Concrete Event 1 closure on `certifiedSchedule cutoff0 eta0`:
1. `eventOneChecks n` indexes all `(center, p, q)` triples in `(grid n)^3` (`card = n^6`).
2. `eventOne_certified_round_tail_le` bounds the per-round Event 1 failure probability
   by `n^6 * exp(-(n^(eta0/10) - 1) + (exp 1 - 1))`.
3. `eventOne_certified_sum_tendsto_zero` shows the `certifiedRounds`-summed Event 1
   failure probability vanishes as `n → ∞`. -/

open GridLineSupports RawNibbleProcess RawNibbleLaw
open NibbleConcreteInstantiation CertificateScheduleSetup
open NibbleGammaEventOne NibbleG1G2Closure NibbleConcreteG1G2G3G4Defs
open Filter
open scoped BigOperators Topology Classical

namespace NibbleConcreteEventOneClosure

noncomputable def eventOneChecks (n : ℕ) : Finset (Point × Point × Point) :=
  (RawNibbleTarget.grid n) ×ˢ ((RawNibbleTarget.grid n) ×ˢ (RawNibbleTarget.grid n))

def eventOneCenter (j : Point × Point × Point) : Point := j.1

noncomputable def eventOneLine (n : ℕ) (j : Point × Point × Point) : Finset Point :=
  (RawNibbleTarget.grid n).filter (fun w => det j.2.1 j.2.2 w = 0)

theorem grid_card_eq (n : ℕ) : (RawNibbleTarget.grid n).card = n ^ 2 := by
  unfold RawNibbleTarget.grid
  rw [Finset.product_eq_sprod, Finset.card_product, Int.card_Ico]
  simp [sq]

theorem eventOneChecks_card_eq (n : ℕ) : (eventOneChecks n).card = n ^ 6 := by
  unfold eventOneChecks
  rw [Finset.card_product, Finset.card_product, grid_card_eq]
  ring

theorem eventOne_certified_round_tail_le (n t : ℕ) (s : State) (hn : 1 ≤ n)
    (hlong : ∀ v, 0 ≤ s.longSurvival v)
    (hG1 : ∀ j ∈ eventOneChecks n,
      hittingWeight (certifiedSchedule cutoff0 eta0 n) t s
        (hittingVertices (certifiedSchedule cutoff0 eta0 n).grid
          (eventOneCenter j) (eventOneLine n j)) ≤ (n : ℝ) ^ (eta0 / 20)) :
    (∑ bits : (certifiedSchedule cutoff0 eta0 n).grid → Bool,
      roundLaw (certifiedSchedule cutoff0 eta0 n) t s bits *
        (if ∃ j ∈ eventOneChecks n,
            (n : ℝ) ^ (eta0 / 10) - 1 <
              ((drawn (certifiedSchedule cutoff0 eta0 n) t s
                  (liftBits (certifiedSchedule cutoff0 eta0 n).grid bits) ∩
                hittingVertices (certifiedSchedule cutoff0 eta0 n).grid
                  (eventOneCenter j) (eventOneLine n j)).card : ℝ)
         then (1 : ℝ) else 0)) ≤
      (n : ℝ) ^ (6 : ℝ) * Real.exp (-((n : ℝ) ^ (eta0 / 10) - 1) + (Real.exp 1 - 1)) := by
  have hside : (certifiedSchedule cutoff0 eta0 n).side = n := rfl
  have hinc : 0 ≤ (certifiedSchedule cutoff0 eta0 n).increment t :=
    NibblePlanBounds.subdividedSchedule_increment_nonneg
      (certifiedStages.map (NibbleRectanglePlan.latticeStage n)) cutoff0 eta0
      (fun r hr => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
        exact certifiedStages_density_nonneg u hu) n t
  have hinc_le : (certifiedSchedule cutoff0 eta0 n).increment t ≤ (n : ℝ) ^ (-eta0 / 5) :=
    certifiedSchedule_increment_le cutoff0 eta0 n t hn
  have hshort : ∀ v, 0 ≤ (certifiedSchedule cutoff0 eta0 n).shortSurvival t v :=
    fun v => NibblePlanBounds.subdividedSchedule_shortSurvival_nonneg
      (certifiedStages.map (NibbleRectanglePlan.latticeStage n)) cutoff0 eta0 n t v
  have hbase := eventOne_union_tail_le (eventOneChecks n) eventOneCenter (eventOneLine n)
    (certifiedSchedule cutoff0 eta0 n) t s eta0_pos (by simpa only [hside] using hn)
    hinc (by simpa only [hside] using hinc_le) hshort hlong
    (by simpa only [hside] using hG1)
  have hcard : ((eventOneChecks n).card : ℝ) = (n : ℝ) ^ (6 : ℝ) := by
    rw [eventOneChecks_card_eq, Nat.cast_pow]
    norm_num
  simpa only [hside, hcard] using hbase

theorem eventOne_certified_sum_tendsto_zero :
    Tendsto (fun n : ℕ =>
      (certifiedRounds eta0 n : ℝ) *
        ((n : ℝ) ^ (6 : ℝ) * Real.exp (-((n : ℝ) ^ (eta0 / 10) - 1) + (Real.exp 1 - 1))))
      atTop (𝓝 0) :=
  eventOne_certified_tendsto_zero eta0_pos

end NibbleConcreteEventOneClosure

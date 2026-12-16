import RawNibbleLaw
import GridDensityTarget
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval

/-! The probability-to-existence step of §4.6 for the actual finite state model.
The probability of the successful output still has to be bounded in §4. -/

open GridLineSupports RawNibbleProcess RawNibbleLaw

namespace RawNibbleTarget

def grid (n : ℕ) : Finset Point :=
  (Finset.Ico (0 : ℤ) n).product (Finset.Ico (0 : ℤ) n)

theorem mem_grid_iff (n : ℕ) (v : Point) :
    v ∈ grid n ↔ GridDensityTarget.inIntGrid n v := by
  simp [grid, GridDensityTarget.inIntGrid, and_assoc]

noncomputable def successProbability (sc : Schedule) (rounds : ℕ) : ℝ := by
  classical
  exact expectationFrom sc (fun s =>
    if 3003 * sc.side ≤ 2000 * (retained s).card then 1 else 0) rounds 0 initial

theorem grid_target_of_success_pos (sc : Schedule) (rounds : ℕ)
    (hgrid : sc.grid = grid sc.side)
    (hinc : ∀ t, 0 ≤ sc.increment t) (hshort : ∀ t v, 0 ≤ sc.shortSurvival t v)
    (hprob : 0 < successProbability sc rounds) :
    GridDensityTarget.target sc.side := by
  classical
  let reward (s : State) : ℝ := if 3003 * sc.side ≤ 2000 * (retained s).card then 1 else 0
  have hx : 0 < expectationFrom sc reward rounds 0 initial := hprob
  obtain ⟨out, hreach, hp⟩ := reachable_of_positive_expectation sc reward hinc hshort
    rounds 0 initial (fun _ => zero_le_one) hx
  have hcard : 3003 * sc.side ≤ 2000 * (retained out).card := by
    by_contra! h
    have hh : ¬ (3003 * sc.side ≤ 2000 * (retained out).card) := not_le.mpr h
    simpa [reward, hh] using hp
  have hraw : out.raw ⊆ sc.grid :=
    reachable_raw_subset_grid sc rounds 0 initial out (Finset.empty_subset _) hreach
  have hinside v (hv : v ∈ out.raw) : GridDensityTarget.inIntGrid sc.side v :=
    (mem_grid_iff sc.side v).mp (hgrid ▸ hraw hv)
  apply GridDensityTarget.target_of_accepted_size sc.side (49 / 144193) out.raw out.arrival
    le_rfl hinside
  have hreal : (3003 : ℝ) * sc.side ≤ 2000 * ((retained out).card : ℝ) := by
    exact_mod_cast hcard
  change (1 - (49 / 144193 : ℝ)) * (144193 / 96000) * sc.side ≤ ((retained out).card : ℝ)
  linarith

end RawNibbleTarget

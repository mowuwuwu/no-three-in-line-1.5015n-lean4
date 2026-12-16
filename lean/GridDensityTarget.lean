import RawConflictDeletion
import Mathlib.Data.Finset.Card
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

open Filter
open scoped Topology

namespace GridDensityTarget

open RawConflictDeletion

def inIntGrid (n : ℕ) (p : Point) : Prop :=
  0 ≤ p.1 ∧ p.1 < (n : ℤ) ∧ 0 ≤ p.2 ∧ p.2 < (n : ℤ)

def toInt (p : ℕ × ℕ) : Point := (p.1, p.2)

def toNat (p : Point) : ℕ × ℕ := (p.1.toNat, p.2.toNat)

private theorem toInt_toNat {n : ℕ} {p : Point} (hp : inIntGrid n p) :
    toInt (toNat p) = p :=
  Prod.ext (Int.toNat_of_nonneg hp.1) (Int.toNat_of_nonneg hp.2.2.1)

/-- The stated density target in the natural grid `{0, …, n-1}²`,
with collinearity tested by an integer determinant. -/
def target (n : ℕ) : Prop :=
  ∃ S : Finset (ℕ × ℕ),
    (∀ p ∈ S, p.1 < n ∧ p.2 < n) ∧
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → y ≠ z → z ≠ x →
      det (toInt x) (toInt y) (toInt z) ≠ 0) ∧
    3003 * n ≤ 2000 * S.card

/-- At the exact threshold, the lower bound is precisely `3003/2000` times
the side length. -/
theorem density_at_threshold (n : ℕ) (ε : ℝ)
    (hε : ε ≤ 49 / 144193) :
    (3003 / 2000 : ℝ) * n ≤ (1 - ε) * (144193 / 96000) * n := by
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg n)
  linarith

theorem target_of_accepted_size (n : ℕ) (ε : ℝ)
    (raw : Finset Point) (round : Point → ℕ)
    (hε : ε ≤ 49 / 144193)
    (hGrid : ∀ p ∈ raw, inIntGrid n p)
    (hSize : (1 - ε) * (144193 / 96000) * n ≤ ((accepted raw round).card : ℝ)) :
    target n := by
  let kept := accepted raw round
  have hKeptGrid : ∀ p ∈ kept, inIntGrid n p :=
    fun p hp => hGrid p (accepted_subset_raw raw round hp)
  have hInjective : Set.InjOn toNat kept := by
    intro p hp q hq hpq
    simpa only [toInt_toNat (hKeptGrid p hp), toInt_toNat (hKeptGrid q hq)] using
      congrArg toInt hpq
  refine ⟨kept.image toNat, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    have hqGrid := hKeptGrid q hq
    have hFirst : ((toNat q).1 : ℤ) = q.1 := Int.toNat_of_nonneg hqGrid.1
    have hSecond : ((toNat q).2 : ℤ) = q.2 := Int.toNat_of_nonneg hqGrid.2.2.1
    constructor
    · exact_mod_cast (hFirst.trans_lt hqGrid.2.1)
    · exact_mod_cast (hSecond.trans_lt hqGrid.2.2.2)
  · intro x hx y hy z hz hxy hyz hzx
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨z', hz', rfl⟩ := Finset.mem_image.mp hz
    rw [toInt_toNat (hKeptGrid x' hx'), toInt_toNat (hKeptGrid y' hy'),
      toInt_toNat (hKeptGrid z' hz')]
    exact accepted_no_three_collinear raw round hx' hy' hz'
      (fun h => hxy (congrArg toNat h)) (fun h => hyz (congrArg toNat h))
      (fun h => hzx (congrArg toNat h))
  · rw [Finset.card_image_of_injOn hInjective]
    have hBound := (density_at_threshold n ε hε).trans hSize
    have hIntegral : (3003 : ℝ) * n ≤ 2000 * kept.card := by
      change _ ≤ 2000 * ((accepted raw round).card : ℝ)
      linarith
    exact_mod_cast hIntegral

/-- The per-size lower bound on the accepted set is a hypothesis. -/
theorem eventually_target_of_accepted_size {ε : ℕ → ℝ}
    (hLimit : Tendsto ε atTop (𝓝 0))
    (hSize : ∀ᶠ n in atTop, ∃ (raw : Finset Point) (round : Point → ℕ),
      (∀ p ∈ raw, inIntGrid n p) ∧
      (1 - ε n) * (144193 / 96000) * n ≤ ((accepted raw round).card : ℝ)) :
    ∀ᶠ n in atTop, target n := by
  have hTolerance := hLimit.eventually_le_const (show (0 : ℝ) < 49 / 144193 by norm_num)
  filter_upwards [hTolerance, hSize] with n hε hn
  obtain ⟨raw, round, hGrid, hCard⟩ := hn
  exact target_of_accepted_size n (ε n) raw round hε hGrid hCard

/-- The gain in the target is fixed at `3/2000` above `3/2`,
and is attained at a positive side length beyond any prescribed starting point. -/
theorem arbitrarily_large_fixed_gain (hTarget : ∀ᶠ n in atTop, target n) (N : ℕ) :
    ∃ n > N, target n := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp hTarget
  exact ⟨max M (N + 1), (Nat.lt_succ_self N).trans_le (le_max_right _ _),
    hM _ (le_max_left _ _)⟩

end GridDensityTarget

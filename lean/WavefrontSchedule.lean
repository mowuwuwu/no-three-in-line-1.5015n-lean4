import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Order.Fin.Basic

/-! The ordered-mask argument in Corollary 1.3. The certificate's bounds on
individual boxes are inputs, as is monotonicity of the eventual Radon operator. -/

namespace WavefrontSchedule

variable {Point : Type*} {K : ℕ}

noncomputable def restrictDensity (ρ : Point → ℝ) (s : Set Point) : Point → ℝ :=
  s.indicator ρ

def through (cells : Fin K → Set Point) (k : Fin K) : Set Point :=
  {x | ∃ i ≤ k, x ∈ cells i}

def wavefront (arrival : Point → ℝ) (t : ℝ) : Set Point := {x | arrival x ≤ t}

private theorem restrict_mono (ρ : Point → ℝ) (hρ : ∀ x, 0 ≤ ρ x)
    {s t : Set Point} (hst : s ⊆ t) :
    restrictDensity ρ s ≤ restrictDensity ρ t := by
  classical
  intro x
  by_cases hx : x ∈ s
  · simp [restrictDensity, Set.indicator_of_mem hx, Set.indicator_of_mem (hst hx)]
  · by_cases hxt : x ∈ t
    · simpa [restrictDensity, Set.indicator_of_notMem hx, Set.indicator_of_mem hxt] using hρ x
    · simp [restrictDensity, Set.indicator_of_notMem hx, Set.indicator_of_notMem hxt]

theorem through_subset_wavefront (cells : Fin K → Set Point) (arrival : Point → ℝ)
    (bound : Fin K → ℝ) (hmono : Monotone bound)
    (hcell : ∀ i, ∀ x ∈ cells i, arrival x ≤ bound i) {s r : Fin K} (hsr : s ≤ r) :
    through cells s ⊆ wavefront arrival (bound r) := by
  intro x hx
  obtain ⟨i, hi, hix⟩ := hx
  exact (hcell i x hix).trans (hmono (hi.trans hsr))

/-- Every active or future rectangle inherits its parent box's certificate at
its own arrival bound. The argument also permits ties among the box bounds. -/
theorem future_cell_bound (ρ : Point → ℝ) (hρ : ∀ x, 0 ≤ ρ x)
    (cells closedCell : Fin K → Set Point) (arrival : Point → ℝ)
    (bound : Fin K → ℝ) (hmono : Monotone bound)
    (hcell : ∀ i, ∀ x ∈ cells i, arrival x ≤ bound i)
    (blocking : (Point → ℝ) → Point → ℝ) (hblocking : Monotone blocking) (target : ℝ)
    (hcert : ∀ r, ∀ x ∈ closedCell r,
      blocking (restrictDensity ρ (wavefront arrival (bound r))) x ≤ target)
    {s r : Fin K} (hsr : s ≤ r) {x : Point} (hx : x ∈ closedCell r) :
    blocking (restrictDensity ρ (through cells s)) x ≤ target :=
  le_trans
    (hblocking (restrict_mono ρ hρ (through_subset_wavefront cells arrival bound hmono hcell hsr)) x)
    (hcert r x hx)

end WavefrontSchedule

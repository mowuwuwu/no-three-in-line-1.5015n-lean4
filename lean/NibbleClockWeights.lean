import RawNibbleProcess
import ClockTaylorBound
import PrimitiveLineDivisors
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval

/-! Fixed-schedule line loads and short-line compensators in §3.1–3.2.
Directions are primitive integer pairs with exactly one orientation. -/

open GridLineSupports PrimitiveLineDivisors
open Bench.Tier1ODE NoThreeInLine.HarmonicLine
open scoped BigOperators

namespace NibbleClockWeights

structure Plan where
  grid : Finset Point
  side : ℕ
  rectangle : ℕ → Finset Point
  increment : ℕ → ℝ
  cutoff : ℕ

def directionSize (d : Point) : ℕ := max d.1.natAbs d.2.natAbs

def stepSize (x y : Point) : ℕ :=
  directionSize (y.1 - x.1, y.2 - x.2) / displacementGCD x y

def shortDirections (A : ℕ) : Finset Point :=
  ((Finset.Icc (-(A : ℤ)) A).product (Finset.Icc (-(A : ℤ)) A)).filter fun d =>
    Int.gcd d.1 d.2 = 1 ∧ (0 < d.1 ∨ d = (0, 1))

def lineVertices (F : Finset Point) (v d : Point) : Finset Point :=
  F.filter fun w => detFromLine v d w = 0

noncomputable def load (plan : Plan) (v d : Point) (t : ℕ) : ℝ :=
  ∑ j ∈ Finset.range t,
    plan.increment j * ((lineVertices (plan.grid ∩ plan.rectangle j) v d).card : ℝ) / plan.side

theorem load_nonneg (plan : Plan) (v d : Point) (t : ℕ)
    (hinc : ∀ j < t, 0 ≤ plan.increment j) : 0 ≤ load plan v d t := by
  unfold load
  exact Finset.sum_nonneg fun j hj =>
    div_nonneg (mul_nonneg (hinc j (Finset.mem_range.mp hj)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

theorem load_succ (plan : Plan) (v d : Point) (t : ℕ) :
    load plan v d (t + 1) = load plan v d t +
      plan.increment t * ((lineVertices (plan.grid ∩ plan.rectangle t) v d).card : ℝ) / plan.side := by
  exact Finset.sum_range_succ _ _

/-- Outside the admissible load interval the arbitrary clock value is zero.
All assertions about the clock equation require the admissible interval. -/
noncomputable def clock (m : ℝ) : ℝ := by
  classical
  exact if h : ∃ u, 0 ≤ u ∧ mu u = m then Classical.choose h else 0

theorem clock_nonneg (m : ℝ) : 0 ≤ clock m := by
  classical
  unfold clock
  split_ifs with h
  · exact (Classical.choose_spec h).1
  · exact le_rfl

theorem clock_equation (m : ℝ) (h0 : 0 ≤ m) (h2 : m < 2) : mu (clock m) = m := by
  classical
  have h : ∃ u, 0 ≤ u ∧ mu u = m := (existsUnique_clock m h0 h2).exists
  simpa only [clock, dite_eq_left h] using (Classical.choose_spec h).2

theorem clock_zero : clock 0 = 0 := by
  have hmu : mu (clock 0) = mu 0 := by
    rw [clock_equation 0 le_rfl (by norm_num)]
    simp [mu]
  exact strictMonoOn_mu.injOn (Set.mem_Ici.mpr (clock_nonneg _)) (Set.mem_Ici.mpr (le_refl (0 : ℝ))) hmu

theorem clock_mono {m m' : ℝ} (h0 : 0 ≤ m) (hle : m ≤ m') (h2 : m' < 2) :
    clock m ≤ clock m' := by
  by_contra! h
  have hmu := strictMonoOn_mu (clock_nonneg m') (clock_nonneg m) h
  rw [clock_equation m' (h0.trans hle) h2, clock_equation m h0 (hle.trans_lt h2)] at hmu
  exact not_lt_of_ge hle hmu

/-- One inverse-clock step for the actual discrete line load. -/
theorem stepped_clock_error (plan : Plan) (v d : Point) (t : ℕ) {c : ℝ}
    (hc : 0 < c) (hinc : ∀ j < t + 1, 0 ≤ plan.increment j)
    (hgap : load plan v d (t + 1) ≤ 2 - 2 * c) :
    let m := load plan v d t
    let m' := load plan v d (t + 1)
    let dload := plan.increment t * ((lineVertices (plan.grid ∩ plan.rectangle t) v d).card : ℝ) /
      plan.side
    |clock m' - clock m - dload / psi (clock m)| ≤ dload ^ 2 / c ^ 3 := by
  intro m m' dload
  have hm : 0 ≤ m := load_nonneg plan v d t (fun j hj => hinc j (Nat.lt_succ_of_lt hj))
  have hstep : m' = m + dload := load_succ plan v d t
  have hdload : 0 ≤ dload :=
    div_nonneg (mul_nonneg (hinc t (Nat.lt_succ_self t)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have hmon : m ≤ m' := by rw [hstep]; exact le_add_of_nonneg_right hdload
  have hlt : m' < 2 := hgap.trans_lt (by linarith)
  have hdiff : m' - m = dload := by rw [hstep]; ring
  have herr := ClockTaylorBound.inverse_clock_error (clock_nonneg m)
    (clock_mono hm hmon hlt) hc
    (by rw [clock_equation m' (hm.trans hmon) hlt]; exact hgap)
  rw [clock_equation m' (hm.trans hmon) hlt, clock_equation m hm (hmon.trans_lt hlt), hdiff] at herr
  exact herr

noncomputable def shortWeight (plan : Plan) (t : ℕ) (v : Point) : ℝ :=
  ∏ d ∈ shortDirections plan.cutoff, psi (clock (load plan v d t))

theorem shortWeight_pos (plan : Plan) (t : ℕ) (v : Point) : 0 < shortWeight plan t v := by
  unfold shortWeight
  exact Finset.prod_pos fun _ _ => psi_pos (clock_nonneg _)

theorem shortWeight_initial (plan : Plan) (v : Point) : shortWeight plan 0 v = 1 := by
  simp [shortWeight, load, clock_zero, psi]

noncomputable def schedule (plan : Plan) : RawNibbleProcess.Schedule :=
  ⟨plan.grid, plan.side, plan.rectangle, plan.increment, shortWeight plan,
    fun v w => plan.cutoff < stepSize v w⟩

theorem schedule_compensator_initial (plan : Plan) (v : Point) :
    RawNibbleProcess.compensator (schedule plan) 0 RawNibbleProcess.initial v = 1 := by
  simp [RawNibbleProcess.compensator, RawNibbleProcess.initial, schedule, shortWeight_initial]

end NibbleClockWeights

import OpenFlipWitness
import RawConflictDeletion
import PrefixBernoulli
import Mathlib.Tactic.Positivity

/-! The deterministic transitions and finite round law of §3.2.
Index `t` counts completed rounds before the next draw. The short-line ODE
weights are supplied by the fixed schedule. At zero denominator, real division
uses Lean's value zero; the stopped estimates use only positive compensators. -/

open GridLineSupports
open scoped BigOperators

namespace RawNibbleProcess

structure Schedule where
  grid : Finset Point
  side : ℕ
  rectangle : ℕ → Finset Point
  increment : ℕ → ℝ
  shortSurvival : ℕ → Point → ℝ
  longDirection : Point → Point → Prop

structure State where
  raw : Finset Point
  longSurvival : Point → ℝ
  arrival : Point → ℕ

def initial : State := ⟨∅, fun _ => 1, fun _ => 0⟩

noncomputable def candidates (sc : Schedule) (t : ℕ) (s : State) : Finset Point := by
  classical
  exact (sc.grid ∩ sc.rectangle t).filter (OpenFlipWitness.IsOpen (s.raw : Set Point))

theorem mem_candidates_iff (sc : Schedule) (t : ℕ) (s : State) (v : Point) :
    v ∈ candidates sc t s ↔
      v ∈ sc.grid ∧ v ∈ sc.rectangle t ∧ OpenFlipWitness.IsOpen (s.raw : Set Point) v := by
  classical
  simp [candidates, and_assoc]

def compensator (sc : Schedule) (t : ℕ) (s : State) (v : Point) : ℝ :=
  sc.shortSurvival t v * s.longSurvival v

noncomputable def sampling (sc : Schedule) (t : ℕ) (s : State) (v : Point) : ℝ := by
  classical
  exact if v ∈ candidates sc t s then
    min 1 (sc.increment t / ((sc.side : ℝ) * compensator sc t s v))
  else 0

theorem sampling_le_one (sc : Schedule) (t : ℕ) (s : State) (v : Point) :
    sampling sc t s v ≤ 1 := by
  classical
  unfold sampling
  split_ifs
  · exact min_le_left _ _
  · norm_num

theorem sampling_nonneg (sc : Schedule) (t : ℕ) (s : State) (v : Point)
    (hinc : 0 ≤ sc.increment t) (hshort : 0 ≤ sc.shortSurvival t v)
    (hlong : 0 ≤ s.longSurvival v) : 0 ≤ sampling sc t s v := by
  classical
  unfold sampling
  split_ifs
  · exact le_min zero_le_one (div_nonneg hinc
      (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hshort hlong)))
  · exact le_rfl

theorem sampling_eq_ratio (sc : Schedule) (t : ℕ) (s : State) (v : Point)
    (hv : v ∈ candidates sc t s)
    (hratio : sc.increment t / ((sc.side : ℝ) * compensator sc t s v) ≤ 1) :
    sampling sc t s v = sc.increment t / ((sc.side : ℝ) * compensator sc t s v) := by
  classical
  simp [sampling, hv, min_eq_right hratio]

/-- The old raw witnesses on the line through `v,w`, with `v` excluded. -/
noncomputable def witnesses (s : State) (v w : Point) : Finset Point := by
  classical
  exact s.raw.filter fun z => z ≠ v ∧ det v w z = 0

noncomputable def longBlockers (sc : Schedule) (t : ℕ) (s : State) (v : Point) : Finset Point := by
  classical
  exact (candidates sc t s).filter fun w =>
    w ≠ v ∧ sc.longDirection v w ∧ (witnesses s v w).card = 1

noncomputable def nextLongSurvival (sc : Schedule) (t : ℕ) (s : State) (v : Point) : ℝ :=
  s.longSurvival v * ∏ w ∈ longBlockers sc t s v, (1 - sampling sc t s w)

noncomputable def drawn (sc : Schedule) (t : ℕ) (s : State) (bits : Point → Bool) : Finset Point :=
  (candidates sc t s).filter fun w => bits w = true

theorem drawn_disjoint_raw (sc : Schedule) (t : ℕ) (s : State) (bits : Point → Bool) :
    Disjoint (drawn sc t s bits) s.raw := by
  refine Finset.disjoint_left.mpr ?_
  intro v hv hraw
  have hc := (Finset.mem_filter.mp hv).1
  exact ((mem_candidates_iff sc t s v).mp hc).2.2.1 hraw

noncomputable def advance (sc : Schedule) (t : ℕ) (s : State) (bits : Point → Bool) : State := by
  classical
  let new := drawn sc t s bits
  exact ⟨s.raw ∪ new, nextLongSurvival sc t s, fun v => if v ∈ new then t + 1 else s.arrival v⟩

noncomputable def run (sc : Schedule) (bits : ℕ → Point → Bool) : ℕ → State
  | 0 => initial
  | t + 1 => advance sc t (run sc bits t) (bits t)

theorem advance_raw_subset (sc : Schedule) (t : ℕ) (s : State) (bits : Point → Bool) :
    s.raw ⊆ (advance sc t s bits).raw := by
  classical
  exact Finset.subset_union_left

theorem run_raw_mono (sc : Schedule) (bits : ℕ → Point → Bool) :
    Monotone (fun t => (run sc bits t).raw) := by
  apply monotone_nat_of_le_succ
  intro t
  exact advance_raw_subset sc t (run sc bits t) (bits t)

theorem run_raw_subset_grid (sc : Schedule) (bits : ℕ → Point → Bool) (t : ℕ) :
    (run sc bits t).raw ⊆ sc.grid := by
  classical
  induction t with
  | zero => exact Finset.empty_subset _
  | succ t ih =>
    intro v hv
    change v ∈ (run sc bits t).raw ∪ drawn sc t (run sc bits t) (bits t) at hv
    rcases Finset.mem_union.mp hv with hv | hv
    · exact ih hv
    · exact ((mem_candidates_iff sc t (run sc bits t) v).mp (Finset.mem_filter.mp hv).1).1

theorem advance_arrival_of_raw (sc : Schedule) (t : ℕ) (s : State)
    (bits : Point → Bool) {v : Point} (hv : v ∈ s.raw) :
    (advance sc t s bits).arrival v = s.arrival v := by
  classical
  have hnew : v ∉ drawn sc t s bits := fun h =>
    Finset.disjoint_left.mp (drawn_disjoint_raw sc t s bits) h hv
  simp [advance, hnew]

theorem advance_arrival_of_drawn (sc : Schedule) (t : ℕ) (s : State)
    (bits : Point → Bool) {v : Point} (hv : v ∈ drawn sc t s bits) :
    (advance sc t s bits).arrival v = t + 1 := by
  classical
  simp [advance, hv]

theorem run_arrival_le (sc : Schedule) (bits : ℕ → Point → Bool) (t : ℕ) {v : Point}
    (hv : v ∈ (run sc bits t).raw) : (run sc bits t).arrival v ≤ t := by
  classical
  induction t with
  | zero => simp [run, initial] at hv
  | succ t ih =>
    change v ∈ (run sc bits t).raw ∪ drawn sc t (run sc bits t) (bits t) at hv
    change (advance sc t (run sc bits t) (bits t)).arrival v ≤ t + 1
    rcases Finset.mem_union.mp hv with hv | hv
    · rw [advance_arrival_of_raw sc t (run sc bits t) (bits t) hv]
      exact (ih hv).trans (Nat.le_succ _)
    · rw [advance_arrival_of_drawn sc t (run sc bits t) (bits t) hv]

/-- Membership at an earlier round is completely determined by the first
arrival in the final raw history. An already drawn point is never redrawn. -/
theorem run_raw_iff_final_arrival (sc : Schedule) (bits : ℕ → Point → Bool)
    {q t : ℕ} (hqt : q ≤ t) (v : Point) :
    v ∈ (run sc bits q).raw ↔
      v ∈ (run sc bits t).raw ∧ (run sc bits t).arrival v ≤ q := by
  classical
  induction t generalizing q with
  | zero =>
    have hq : q = 0 := Nat.eq_zero_of_le_zero hqt
    simp [hq, run, initial]
  | succ t ih =>
    rcases eq_or_lt_of_le hqt with hq | hq
    · subst q
      exact ⟨fun h => ⟨h, run_arrival_le sc bits _ h⟩, And.left⟩
    · have hle : q ≤ t := Nat.le_of_lt_succ hq
      rw [ih hle]
      constructor
      · rintro ⟨hm, hr⟩
        refine ⟨advance_raw_subset sc t (run sc bits t) (bits t) hm, ?_⟩
        simpa only [run, advance_arrival_of_raw sc t (run sc bits t) (bits t) hm] using hr
      · rintro ⟨hm, hr⟩
        change v ∈ (run sc bits t).raw ∪ drawn sc t (run sc bits t) (bits t) at hm
        change (advance sc t (run sc bits t) (bits t)).arrival v ≤ q at hr
        rcases Finset.mem_union.mp hm with hm | hm
        · exact ⟨hm, by rwa [advance_arrival_of_raw sc t (run sc bits t) (bits t) hm] at hr⟩
        · rw [advance_arrival_of_drawn sc t (run sc bits t) (bits t) hm] at hr
          exact (Nat.not_le_of_gt hq hr).elim

theorem run_longSurvival_nonneg (sc : Schedule) (bits : ℕ → Point → Bool) (t : ℕ) (v : Point) :
    0 ≤ (run sc bits t).longSurvival v := by
  induction t with
  | zero => exact zero_le_one
  | succ t ih =>
    change 0 ≤ nextLongSurvival sc t (run sc bits t) v
    exact mul_nonneg ih (Finset.prod_nonneg fun w _ =>
      sub_nonneg.mpr (sampling_le_one sc t (run sc bits t) w))

theorem run_congr (sc : Schedule) (bits other : ℕ → Point → Bool) (t : ℕ)
    (hagrees : ∀ j < t, bits j = other j) : run sc bits t = run sc other t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run, run, ih (fun j hj => hagrees j (Nat.lt_succ_of_lt hj)), hagrees t (Nat.lt_succ_self t)]

/-- The compensator after round `t+1` is computed using the history only
through round `t`. In particular it ignores the current Bernoulli draw. -/
theorem compensator_predictable (sc : Schedule) (bits other : ℕ → Point → Bool) (t : ℕ)
    (hagrees : ∀ j < t, bits j = other j) (v : Point) :
    compensator sc (t + 1) (run sc bits (t + 1)) v =
      compensator sc (t + 1) (run sc other (t + 1)) v := by
  change sc.shortSurvival (t + 1) v * nextLongSurvival sc t (run sc bits t) v =
    sc.shortSurvival (t + 1) v * nextLongSurvival sc t (run sc other t) v
  rw [run_congr sc bits other t hagrees]

noncomputable def retained (s : State) : Finset Point :=
  RawConflictDeletion.accepted s.raw s.arrival

theorem retained_no_three_collinear (s : State) {v w z : Point}
    (hv : v ∈ retained s) (hw : w ∈ retained s) (hz : z ∈ retained s)
    (hvw : v ≠ w) (hwz : w ≠ z) (hzv : z ≠ v) : det v w z ≠ 0 :=
  RawConflictDeletion.accepted_no_three_collinear s.raw s.arrival hv hw hz hvw hwz hzv

/-- Use the original finite Bernoulli law on grid coordinates. Noncandidate
coordinates have probability zero of appearing in a draw. -/
noncomputable def roundLaw (sc : Schedule) (t : ℕ) (s : State) (bits : sc.grid → Bool) : ℝ :=
  PrefixBernoulli.law (fun w : sc.grid => sampling sc t s w.val) bits

theorem roundLaw_sum (sc : Schedule) (t : ℕ) (s : State) :
    ∑ bits : sc.grid → Bool, roundLaw sc t s bits = 1 := by
  have h := PrefixBernoulli.kernel_sum (fun w : sc.grid => sampling sc t s w) ∅ (fun _ => false)
  simpa [roundLaw, PrefixBernoulli.kernel, PrefixBernoulli.coordinate, PrefixBernoulli.law] using h

theorem roundLaw_nonneg (sc : Schedule) (t : ℕ) (s : State) (bits : sc.grid → Bool)
    (hinc : 0 ≤ sc.increment t) (hshort : ∀ v, 0 ≤ sc.shortSurvival t v)
    (hlong : ∀ v, 0 ≤ s.longSurvival v) :
    0 ≤ roundLaw sc t s bits := by
  have h := PrefixBernoulli.kernel_nonneg (fun w : sc.grid => sampling sc t s w) ∅
    (fun _ => false) bits
    (fun w => sampling_nonneg sc t s w hinc (hshort w) (hlong w))
    (fun w => sampling_le_one sc t s w)
  simpa [roundLaw, PrefixBernoulli.kernel, PrefixBernoulli.coordinate, PrefixBernoulli.law] using h

theorem roundLaw_eq_zero_of_noncandidate (sc : Schedule) (t : ℕ) (s : State)
    (bits : sc.grid → Bool) (w : sc.grid) (hw : w.val ∉ candidates sc t s)
    (hdraw : bits w = true) : roundLaw sc t s bits = 0 := by
  classical
  unfold roundLaw PrefixBernoulli.law
  apply Finset.prod_eq_zero (Finset.mem_univ w)
  simp [PrefixBernoulli.weight, sampling, hw, hdraw]

end RawNibbleProcess

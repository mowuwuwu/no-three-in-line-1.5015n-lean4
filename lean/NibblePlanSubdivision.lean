import NibbleClockWeights
import RawNibbleTarget
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Subdivide the fixed rectangular stages into the actual equal increments
of §3.1, retaining the stage order and preserving every discrete line load. -/

open GridLineSupports NibbleClockWeights
open Filter
open scoped BigOperators Topology

namespace NibblePlanSubdivision

structure Stage where
  rectangle : Finset Point
  density : ℝ

noncomputable def pieces (scale density : ℝ) : ℕ :=
  ⌈density * scale⌉₊

noncomputable def splitStage (scale : ℝ) (s : Stage) : List Stage :=
  List.replicate (pieces scale s.density) ⟨s.rectangle, s.density / pieces scale s.density⟩

noncomputable def rounds (scale : ℝ) (stages : List Stage) : List Stage :=
  stages.flatMap (splitStage scale)

theorem mem_rounds (scale : ℝ) (stages : List Stage) {r : Stage}
    (hr : r ∈ rounds scale stages) :
    ∃ s ∈ stages, 0 < pieces scale s.density ∧
      r.rectangle = s.rectangle ∧ r.density = s.density / pieces scale s.density := by
  obtain ⟨s, hs, hr⟩ := List.mem_flatMap.mp hr
  have hrep := List.mem_replicate.mp hr
  rcases hrep with ⟨hn, heq⟩
  exact ⟨s, hs, Nat.pos_of_ne_zero hn, by rw [heq], by rw [heq]⟩

theorem pieces_pos {scale d : ℝ} (hs : 0 < scale) (hd : 0 < d) :
    0 < pieces scale d :=
  Nat.ceil_pos.mpr (mul_pos hd hs)

theorem density_bounds {scale d : ℝ} (hs : 0 < scale) (hd : 1 ≤ d * scale) :
    1 / (2 * scale) ≤ d / (pieces scale d : ℝ) ∧
      d / (pieces scale d : ℝ) ≤ 1 / scale := by
  have hm : 0 < d * scale := zero_lt_one.trans_le hd
  have hp : (0 : ℝ) < pieces scale d := by
    exact_mod_cast Nat.ceil_pos.mpr hm
  have hceil : d * scale ≤ (pieces scale d : ℝ) := Nat.le_ceil _
  have hceil' : (pieces scale d : ℝ) ≤ 2 * (d * scale) := by
    have h := Nat.ceil_lt_add_one hm.le
    change (pieces scale d : ℝ) < d * scale + 1 at h
    linarith
  constructor
  · apply (div_le_div_iff₀ (by positivity) hp).mpr
    linarith [show d * (2 * scale) = 2 * (d * scale) by ring]
  · apply (div_le_div_iff₀ hp hs).mpr
    simpa using hceil

theorem all_round_densities_nonneg (scale : ℝ) (stages : List Stage)
    (hstage : ∀ s ∈ stages, 0 ≤ s.density) :
    ∀ r ∈ rounds scale stages, 0 ≤ r.density := by
  intro r hr
  obtain ⟨s, hs, _, _, hρ⟩ := mem_rounds scale stages hr
  rw [hρ]
  exact div_nonneg (hstage s hs) (Nat.cast_nonneg _)

/-- Weighted sum over the subrounds equals the stage sum for every rectangle
functional, including mass, line count and discrete line load. -/
theorem refinement_preserves_sum (scale : ℝ) (hs : 0 < scale) (stages : List Stage)
    (hstage : ∀ s ∈ stages, 0 ≤ s.density) (f : Finset Point → ℝ) :
    ((rounds scale stages).map (fun r => r.density * f r.rectangle)).sum =
      (stages.map (fun r => r.density * f r.rectangle)).sum := by
  induction stages with
  | nil => simp [rounds]
  | cons s tail ih =>
    simp only [rounds, List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    rw [show (List.map (fun r => r.density * f r.rectangle) (List.flatMap (splitStage scale) tail)).sum =
      (List.map (fun r => r.density * f r.rectangle) tail).sum from
      ih (fun r hr => hstage r (List.mem_cons_of_mem _ hr))]
    congr 1
    have hd := hstage s List.mem_cons_self
    rcases eq_or_lt_of_le hd with he | hpos
    · simp [splitStage, pieces, ← he]
    · have hn : (pieces scale s.density : ℝ) ≠ 0 := by
        exact_mod_cast (pieces_pos hs hpos).ne'
      simp only [splitStage, List.map_replicate, List.sum_replicate, nsmul_eq_mul]
      field_simp

/-- Each positive stage eventually meets the lower-size premise for the
equal-increment estimate with scale \(n^\varepsilon\). -/
theorem eventually_large_product {d ε : ℝ} (hd : 0 < d) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ d * (n : ℝ) ^ ε := by
  have hscale : Tendsto (fun n : ℕ => (n : ℝ) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  filter_upwards [(tendsto_atTop.mp hscale) (1 / d)] with n hn
  have h := (div_le_iff₀ hd).mp hn
  simpa [mul_comm] using h

theorem eventually_all_stage_products (stages : List Stage) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ s ∈ stages, 0 < s.density → 1 ≤ s.density * (n : ℝ) ^ ε := by
  induction stages with
  | nil => simp
  | cons r rs ih =>
    have hhead : ∀ᶠ n : ℕ in atTop, 0 < r.density → 1 ≤ r.density * (n : ℝ) ^ ε := by
      by_cases hp : 0 < r.density
      · exact (eventually_large_product hp hε).mono fun _ hn _ => hn
      · exact Eventually.of_forall fun _ hn => False.elim (hp hn)
    filter_upwards [hhead, ih] with n hn htail
    intro s hs
    rcases List.mem_cons.mp hs with heq | hs
    · subst s
      exact hn
    · exact htail s hs

/-- The round count differs from the scaled sum of stage densities by at
most the number of original stages. Zero-density stages add no rounds. -/
theorem round_count_bounds (scale : ℝ) (hs : 0 ≤ scale) (stages : List Stage)
    (hstage : ∀ s ∈ stages, 0 ≤ s.density) :
    scale * (stages.map Stage.density).sum ≤ ((rounds scale stages).length : ℝ) ∧
      ((rounds scale stages).length : ℝ) ≤ scale * (stages.map Stage.density).sum + stages.length := by
  induction stages with
  | nil => simp [rounds]
  | cons s tail ih =>
    obtain ⟨hlo, hhi⟩ := ih (fun q hq => hstage q (List.mem_cons_of_mem _ hq))
    have hp : s.density * scale ≤ (pieces scale s.density : ℝ) := Nat.le_ceil _
    have hpp : (pieces scale s.density : ℝ) ≤ s.density * scale + 1 :=
      (Nat.ceil_lt_add_one (mul_nonneg (hstage s List.mem_cons_self) hs)).le
    simp only [rounds, List.flatMap_cons, List.length_append, splitStage, List.length_replicate,
      List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    change _ ≤ (pieces scale s.density : ℝ) + ((rounds scale tail).length : ℝ) ∧
      (pieces scale s.density : ℝ) + ((rounds scale tail).length : ℝ) ≤ _
    constructor <;> linarith [show scale * (s.density + (tail.map Stage.density).sum) =
      s.density * scale + scale * (tail.map Stage.density).sum by ring]

/-- Use the natural \([0,n)^2\) integer grid and totalize the round list by
zero increments after its last entry. -/
noncomputable def makePlan (n cutoff : ℕ) (rs : List Stage) : Plan :=
  ⟨RawNibbleTarget.grid n, n,
    fun t => (rs[t]?.getD ⟨∅, 0⟩).rectangle,
    fun t => (rs[t]?.getD ⟨∅, 0⟩).density,
    cutoff⟩

theorem makePlan_increment_nonneg (n cutoff : ℕ) (rs : List Stage)
    (hrs : ∀ r ∈ rs, 0 ≤ r.density) (t : ℕ) :
    0 ≤ (makePlan n cutoff rs).increment t := by
  cases h : rs[t]? with
  | none => simp [makePlan, h]
  | some r => simpa [makePlan, h] using hrs r (List.mem_of_getElem? h)

end NibblePlanSubdivision

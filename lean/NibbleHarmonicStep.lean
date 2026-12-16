import RelativeHarmonicDrift
import NibbleClockWeights
import NibbleOverlapFactors

/-! Lemma 3.2 for the finite PrefixBernoulli nibble law and the actual
stepped line clock from NibbleClockWeights. -/

open Bench.Tier1ODE NoThreeInLine.HarmonicLine NoThreeInLine.Activation
open RelativeHarmonicDrift NibbleClockWeights NibbleOverlapFactors
open PrefixBernoulli
open scoped BigOperators

namespace NibbleHarmonicStep

section FiniteLaw

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def hits (C : Finset ι) (ω : ι → Bool) : ℕ :=
  (C.filter fun z => ω z = true).card

omit [Fintype ι] [DecidableEq ι] in
theorem hits_eq_zero_iff (C : Finset ι) (ω : ι → Bool) :
    hits C ω = 0 ↔ ∀ z ∈ C, ω z = false := by
  unfold hits
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h z hz
    cases hb : ω z
    · rfl
    · exact absurd hb (h hz)
  · intro h z hz htrue
    have : ω z = false := h z hz
    simp [this] at htrue

omit [Fintype ι] in
theorem hits_eq_one_iff (C : Finset ι) (ω : ι → Bool) :
    hits C ω = 1 ↔ ∃ u ∈ C, (∀ z ∈ ({u} : Finset ι), ω z = true) ∧
      (∀ z ∈ C.erase u, ω z = false) := by
  unfold hits
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨u, hu⟩
    have huMem : u ∈ C.filter fun z => ω z = true := by simp [hu]
    obtain ⟨huC, huTrue⟩ := Finset.mem_filter.mp huMem
    refine ⟨u, huC, ?_, ?_⟩
    · intro z hz
      rw [Finset.mem_singleton.mp hz]
      exact huTrue
    · intro z hz
      obtain ⟨hzu, hzC⟩ := Finset.mem_erase.mp hz
      cases hb : ω z
      · rfl
      · exfalso
        have hzMem : z ∈ C.filter fun w => ω w = true := Finset.mem_filter.mpr ⟨hzC, hb⟩
        rw [hu, Finset.mem_singleton] at hzMem
        exact hzu hzMem
  · rintro ⟨u, huC, htake, havoid⟩
    refine ⟨u, ?_⟩
    ext z
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hzC, hzTrue⟩
      by_contra hzu
      have : ω z = false := havoid z (Finset.mem_erase.mpr ⟨hzu, hzC⟩)
      simp [this] at hzTrue
    · rintro rfl
      exact ⟨huC, htake z (Finset.mem_singleton_self z)⟩

theorem sum_law_hits_zero (p : ι → ℝ) (C : Finset ι) :
    (∑ ω : ι → Bool, if hits C ω = 0 then law p ω else 0) = ∏ z ∈ C, (1 - p z) := by
  have heq : (∑ ω : ι → Bool, if hits C ω = 0 then law p ω else 0) =
      ∑ ω : ι → Bool, if (∀ z ∈ (∅ : Finset ι), ω z = true) ∧ (∀ z ∈ C, ω z = false)
        then law p ω else 0 := by
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp [hits_eq_zero_iff]
  rw [heq, include_avoid_cylinder p ∅ C (Finset.disjoint_empty_left C)]
  simp

theorem sum_law_hits_one (p : ι → ℝ) (C : Finset ι) :
    (∑ ω : ι → Bool, if hits C ω = 1 then law p ω else 0) =
      ∑ u ∈ C, p u * ∏ z ∈ C.erase u, (1 - p z) := by
  have hpart (ω : ι → Bool) :
      (if hits C ω = 1 then law p ω else 0) =
        ∑ u ∈ C, if (∀ z ∈ ({u} : Finset ι), ω z = true) ∧ (∀ z ∈ C.erase u, ω z = false)
          then law p ω else 0 := by
    by_cases h1 : hits C ω = 1
    · simp only [h1, ↓reduceIte]
      obtain ⟨u, huC, htake, havoid⟩ := (hits_eq_one_iff C ω).mp h1
      symm
      rw [Finset.sum_eq_single u]
      · split_ifs with hcond
        · rfl
        · exact absurd ⟨htake, havoid⟩ hcond
      · intro v hv hvu
        have hfalse : ¬ ((∀ z ∈ ({v} : Finset ι), ω z = true) ∧
            (∀ z ∈ C.erase v, ω z = false)) := by
          rintro ⟨ht, _⟩
          have : ω v = true := ht v (Finset.mem_singleton_self v)
          have : ω v = false := havoid v (Finset.mem_erase.mpr ⟨hvu, hv⟩)
          simp_all
        exact ite_eq_right_iff.mpr fun h => absurd h hfalse
      · intro hnot
        exact absurd huC hnot
    · simp only [h1, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun u hu => ?_
      have hfalse : ¬ ((∀ z ∈ ({u} : Finset ι), ω z = true) ∧
          (∀ z ∈ C.erase u, ω z = false)) := by
        rintro ⟨ht, ha⟩
        exact h1 ((hits_eq_one_iff C ω).mpr ⟨u, hu, ht, ha⟩)
      exact ite_eq_right_iff.mpr fun h => absurd h hfalse
  simp_rw [hpart]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [include_avoid_cylinder p {u} (C.erase u) (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase u C))]
  simp

theorem harmonic_of_two_le {k : ℕ} (hk : 2 ≤ k) (u uStar : ℝ) :
    NoThreeInLine.HarmonicLine.harmonic k u uStar = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp [NoThreeInLine.HarmonicLine.harmonic, survival]

theorem finite_law_compensated_relative_error (p : ι → Set.Icc (0 : ℝ) 1) (C : Finset ι)
    (s : ℕ) (hs : s < 2) {u v horizon U : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v) (hvh : v ≤ horizon) (hU : horizon - u ≤ U) :
    let m := ∑ z ∈ C, (p z : ℝ)
    |(∑ ω : ι → Bool, law (fun z => (p z : ℝ)) ω *
        (harmonic (s + hits C ω) v horizon * (psi u / psi v))) -
      harmonic s u horizon| ≤
      harmonic s u horizon * (Real.exp U * (2 * m ^ 2 + (2 + (v - u)) * |m - (v - u)|)) := by
  intro m
  let q : ι → ℝ := fun z => (p z : ℝ)
  let pZero := (MeasureTheory.Measure.pi (fun z =>
    ProbabilityTheory.bernoulliMeasure true false (p z))).real {ω | ∀ z ∈ C, ω z = false}
  let pOne := (MeasureTheory.Measure.pi (fun z =>
    ProbabilityTheory.bernoulliMeasure true false (p z))).real (⋃ z ∈ C, uniqueHit C z)
  have hp0 : pZero = ∑ ω : ι → Bool, if hits C ω = 0 then law q ω else 0 := by
    dsimp only [pZero]
    rw [noHit_probability p C, sum_law_hits_zero q C]
  have hp1 : pOne = ∑ ω : ι → Bool, if hits C ω = 1 then law q ω else 0 := by
    dsimp only [pOne]
    rw [oneHit_probability p C, sum_law_hits_one q C]
  have hsplit : (∑ ω : ι → Bool, law q ω *
        (harmonic (s + hits C ω) v horizon * (psi u / psi v))) =
      (pZero * harmonic s v horizon + pOne * harmonic (s + 1) v horizon) * (psi u / psi v) := by
    have hterm (ω : ι → Bool) :
        law q ω * (harmonic (s + hits C ω) v horizon * (psi u / psi v)) =
          ((if hits C ω = 0 then law q ω else 0) * harmonic s v horizon +
            (if hits C ω = 1 then law q ω else 0) * harmonic (s + 1) v horizon) *
            (psi u / psi v) := by
      rcases eq_or_ne (hits C ω) 0 with h0 | h0
      · simp [h0, mul_assoc]
      · rcases eq_or_ne (hits C ω) 1 with h1 | h1
        · simp [h1, mul_assoc]
        · have hge : 2 ≤ s + hits C ω := by omega
          rw [harmonic_of_two_le hge v horizon]
          simp [h0, h1]
    simp_rw [hterm, ← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_mul, ← hp0, ← hp1]
  rw [hsplit]
  exact compensated_relative_error p C s hs hu huv hvh hU

end FiniteLaw

section SteppedPlan

/-- Combine Lemma 3.2 with Lemma 3.1(1) for a stepped schedule plan.
Given an actual mean discrepancy `|m - dload / psi (clock load_t)| ≤ delta`,
the discrete harmonic expectation matches the previous harmonic value up to
explicit quadratic-in-increment and `delta` relative errors. -/
theorem plan_step_relative_error {ι : Type*} [Fintype ι] [DecidableEq ι]
    (plan : Plan) (x d : GridLineSupports.Point) (t horizonRound : ℕ)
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
    |(∑ ω : ι → Bool, law (fun z => (p z : ℝ)) ω *
        (harmonic (s + hits C ω) v horizon * (psi u / psi v))) -
      harmonic s u horizon| ≤
      harmonic s u horizon *
        (Real.exp U * (2 * m ^ 2 + (2 + (v - u)) * (delta + dload ^ 2 / c ^ 3))) := by
  intro u v horizon m dload
  have hm0 : 0 ≤ load plan x d t :=
    load_nonneg plan x d t (fun j hj => hinc j (hj.trans_le (Nat.le_trans (Nat.le_succ t) ht)))
  have hm1 : 0 ≤ load plan x d (t + 1) :=
    load_nonneg plan x d (t + 1) (fun j hj => hinc j (hj.trans_le ht))
  have hmono_load : ∀ {a b : ℕ}, a ≤ b → b ≤ horizonRound → load plan x d a ≤ load plan x d b := by
    intro a b hab hb
    unfold load
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) fun j hj _ =>
      div_nonneg (mul_nonneg (hinc j ((Finset.mem_range.mp hj).trans_le hb)) (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)
  have hlt_h : load plan x d horizonRound < 2 := hgap.trans_lt (by linarith)
  have hlt1 : load plan x d (t + 1) < 2 :=
    (hmono_load ht le_rfl).trans_lt hlt_h
  have hu0 : 0 ≤ u := clock_nonneg _
  have huv : u ≤ v :=
    clock_mono hm0 (hmono_load (Nat.le_succ t) ht) hlt1
  have hvh : v ≤ horizon :=
    clock_mono hm1 (hmono_load ht le_rfl) hlt_h
  have hUh : horizon - u ≤ U := by
    linarith [hu0]
  have hgap1 : load plan x d (t + 1) ≤ 2 - 2 * c :=
    (hmono_load ht le_rfl).trans hgap
  have hclk := stepped_clock_error plan x d t hc
    (fun j hj => hinc j (hj.trans_le ht)) hgap1
  have hm_err : |m - (v - u)| ≤ delta + dload ^ 2 / c ^ 3 := by
    have htri : |m - (v - u)| ≤ |m - dload / psi u| + |v - u - dload / psi u| := by
      rw [show m - (v - u) = (m - dload / psi u) - (v - u - dload / psi u) by ring]
      exact abs_sub _ _
    exact htri.trans (add_le_add hdelta hclk)
  have hbase := finite_law_compensated_relative_error p C s hs hu0 huv hvh hUh
  have hv_u : 0 ≤ 2 + (v - u) := by linarith [sub_nonneg.mpr huv]
  have hhar_nonneg : 0 ≤ harmonic s u horizon := by
    unfold NoThreeInLine.HarmonicLine.harmonic
    have hs_pos := survival_pos hs (sub_nonneg.mpr (huv.trans hvh))
    have hpu := psi_pos hu0
    have hph := psi_pos (hu0.trans (huv.trans hvh))
    positivity
  refine hbase.trans ?_
  gcongr

end SteppedPlan

end NibbleHarmonicStep

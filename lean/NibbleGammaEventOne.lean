import RawNibbleTarget
import WeightedBernoulliChernoff
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Event 1 of the one-tightened good event in Lemma 4.3a, for the actual
conditional round law and the point-line hitting score. -/

open GridLineSupports RawNibbleProcess RawNibbleLaw
open scoped BigOperators Classical

namespace NibbleGammaEventOne

/-- Vertices whose line through `center` meets the grid trace of the test line. -/
noncomputable def hittingVertices (grid : Finset Point) (center : Point) (line : Finset Point) :
    Finset Point :=
  grid.filter fun v => v ≠ center ∧ ∃ w ∈ line, det center v w = 0

/-- The part of a vertex set eligible to be sampled in the current round. -/
noncomputable def eligible (sc : Schedule) (t : ℕ) (s : State) (B : Finset Point) : Finset Point :=
  candidates sc t s ∩ B

noncomputable def hittingWeight (sc : Schedule) (t : ℕ) (s : State) (B : Finset Point) : ℝ :=
  ∑ v ∈ eligible sc t s B, 1 / ((sc.side : ℝ) * compensator sc t s v)

private noncomputable def coeff (sc : Schedule) (t : ℕ) (s : State) (B : Finset Point)
    (v : sc.grid) : ℝ := if v.val ∈ eligible sc t s B then 1 else 0

theorem score_eq_drawn_card (sc : Schedule) (t : ℕ) (s : State) (B : Finset Point)
    (bits : sc.grid → Bool) :
    WeightedBernoulliChernoff.score (coeff sc t s B) bits =
      ((drawn sc t s (liftBits sc.grid bits) ∩ B).card : ℝ) := by
  let W := drawn sc t s (liftBits sc.grid bits) ∩ B
  have hW : W ⊆ sc.grid := fun v hv =>
    ((mem_candidates_iff sc t s v).mp (Finset.mem_filter.mp (Finset.mem_inter.mp hv).1).1).1
  calc
    _ = ∑ v : sc.grid, if v.val ∈ W then (1 : ℝ) else 0 := by
      unfold WeightedBernoulliChernoff.score
      apply Finset.sum_congr rfl
      intro v _
      have hlift : liftBits sc.grid bits v.val = bits v := liftBits_at sc.grid bits v
      by_cases hC : v.val ∈ candidates sc t s
      · by_cases hB : v.val ∈ B <;> cases hv : bits v <;>
          simp [coeff, eligible, W, drawn, hlift, hC, hB, hv, PrefixBernoulli.bit]
      · simp [coeff, eligible, W, drawn, hC]
    _ = ∑ v ∈ sc.grid, if v ∈ W then (1 : ℝ) else 0 := by
      rw [Finset.univ_eq_attach, Finset.sum_attach sc.grid (fun v => if v ∈ W then (1 : ℝ) else 0)]
    _ = _ := by
      have hfilter : sc.grid.filter (· ∈ W) = W := by
        ext v
        simp only [Finset.mem_filter]
        exact ⟨And.right, fun hv => ⟨hW hv, hv⟩⟩
      rw [Finset.sum_boole, hfilter]

/-- The exact capped sampling law only reduces the weighted linear mean.
This is the conditional `Δρ H*` estimate used for Event 1. -/
theorem mean_le_increment_mul_hittingWeight (sc : Schedule) (t : ℕ) (s : State)
    (B : Finset Point) :
    (∑ v : sc.grid, sampling sc t s v.val * coeff sc t s B v) ≤
      sc.increment t * hittingWeight sc t s B := by
  unfold coeff
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [Finset.univ_eq_attach, Finset.sum_attach sc.grid
    (fun v => if v ∈ eligible sc t s B then sampling sc t s v else 0), ← Finset.sum_filter]
  have hfilter : sc.grid.filter (· ∈ eligible sc t s B) = eligible sc t s B := by
    ext v
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun hv =>
      ⟨((mem_candidates_iff sc t s v).mp (Finset.mem_inter.mp hv).1).1, hv⟩⟩
  rw [hfilter, hittingWeight, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v hv
  have hC := (Finset.mem_inter.mp hv).1
  simp [sampling, hC, div_eq_mul_inv]

theorem hittingWeight_nonneg (sc : Schedule) (t : ℕ) (s : State) (B : Finset Point)
    (hshort : ∀ v, 0 ≤ sc.shortSurvival t v) (hlong : ∀ v, 0 ≤ s.longSurvival v) :
    0 ≤ hittingWeight sc t s B := by
  unfold hittingWeight
  exact Finset.sum_nonneg fun v _ => div_nonneg zero_le_one
    (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hshort v) (hlong v)))

/-- Exponential Chernoff bound for the actual count in a prescribed vertex
set, conditional on the round-start state. -/
theorem drawnSet_tail_le (sc : Schedule) (t : ℕ) (s : State) (B : Finset Point)
    (threshold μ : ℝ) (hinc : 0 ≤ sc.increment t)
    (hshort : ∀ v, 0 ≤ sc.shortSurvival t v) (hlong : ∀ v, 0 ≤ s.longSurvival v)
    (hμ : sc.increment t * hittingWeight sc t s B ≤ μ) :
    (∑ bits : sc.grid → Bool, roundLaw sc t s bits *
      (if threshold < ((drawn sc t s (liftBits sc.grid bits) ∩ B).card : ℝ) then (1 : ℝ) else 0)) ≤
      Real.exp (-threshold + (Real.exp 1 - 1) * μ) := by
  let p (v : sc.grid) := sampling sc t s v.val
  let c := coeff sc t s B
  have h0 v : 0 ≤ p v := sampling_nonneg sc t s v.val hinc (hshort v.val) (hlong v.val)
  have h1 v : p v ≤ 1 := sampling_le_one sc t s v.val
  have hmean := (mean_le_increment_mul_hittingWeight sc t s B).trans hμ
  have hsum : (∑ v, p v * (Real.exp (1 * c v) - 1)) =
      (Real.exp 1 - 1) * ∑ v, p v * c v := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    unfold c coeff
    split_ifs <;> simp [mul_comm]
  have htail := WeightedBernoulliChernoff.upper_tail p c 1 threshold zero_le_one h0 h1
  calc
    _ ≤ ∑ bits : sc.grid → Bool, PrefixBernoulli.law p bits *
          (if threshold ≤ WeightedBernoulliChernoff.score c bits then (1 : ℝ) else 0) := by
      apply Finset.sum_le_sum
      intro bits _
      apply mul_le_mul_of_nonneg_left _ (roundLaw_nonneg sc t s bits hinc hshort hlong)
      rw [score_eq_drawn_card sc t s B bits]
      by_cases hp : threshold < ((drawn sc t s (liftBits sc.grid bits) ∩ B).card : ℝ)
      · simp [hp, hp.le]
      · by_cases hq : threshold ≤ ((drawn sc t s (liftBits sc.grid bits) ∩ B).card : ℝ) <;> simp [hp, hq]
    _ ≤ _ := by
      apply htail.trans
      rw [hsum]
      apply Real.exp_le_exp.mpr
      have hexp : 0 ≤ Real.exp 1 - 1 := sub_nonneg.mpr (Real.one_le_exp (by norm_num))
      change (∑ v, p v * c v) ≤ μ at hmean
      linarith only [mul_le_mul_of_nonneg_left hmean hexp]

/-- The tightened point-line hitting test from Lemma 4.3a. Its conditional
mean uses the preceding state's weighted hitting cap from (G1). -/
theorem eventOne_tail_le (sc : Schedule) (t : ℕ) (s : State) (center : Point)
    (line : Finset Point) {η : ℝ} (hη : 0 < η) (hn : 1 ≤ sc.side)
    (hinc : 0 ≤ sc.increment t) (hinc_le : sc.increment t ≤ (sc.side : ℝ) ^ (-η / 5))
    (hshort : ∀ v, 0 ≤ sc.shortSurvival t v) (hlong : ∀ v, 0 ≤ s.longSurvival v)
    (hG1 : hittingWeight sc t s (hittingVertices sc.grid center line) ≤ (sc.side : ℝ) ^ (η / 20)) :
    let B := hittingVertices sc.grid center line
    (∑ bits : sc.grid → Bool, roundLaw sc t s bits *
      (if (sc.side : ℝ) ^ (η / 10) - 1 <
          ((drawn sc t s (liftBits sc.grid bits) ∩ B).card : ℝ) then (1 : ℝ) else 0)) ≤
      Real.exp (-((sc.side : ℝ) ^ (η / 10) - 1) + (Real.exp 1 - 1)) := by
  have hnR : (1 : ℝ) ≤ sc.side := by exact_mod_cast hn
  let B := hittingVertices sc.grid center line
  have hμ : sc.increment t * hittingWeight sc t s B ≤ 1 := by
    calc
      _ ≤ (sc.side : ℝ) ^ (-η / 5) * (sc.side : ℝ) ^ (η / 20) :=
        mul_le_mul hinc_le hG1 (hittingWeight_nonneg sc t s B hshort hlong) (by positivity)
      _ = (sc.side : ℝ) ^ (-η / 5 + η / 20) :=
        (Real.rpow_add (zero_lt_one.trans_le hnR) _ _).symm
      _ ≤ _ := Real.rpow_le_one_of_one_le_of_nonpos hnR (by linarith)
  simpa using drawnSet_tail_le sc t s B ((sc.side : ℝ) ^ (η / 10) - 1) 1 hinc hshort hlong hμ

/-- Union bound for the actual Event 1 tests at one frozen past state. The
family may index pairs of selected vertices and distinct grid line traces. -/
theorem eventOne_union_tail_le {J : Type*} (checks : Finset J)
    (center : J → Point) (line : J → Finset Point) (sc : Schedule) (t : ℕ) (s : State)
    {η : ℝ} (hη : 0 < η) (hn : 1 ≤ sc.side)
    (hinc : 0 ≤ sc.increment t) (hinc_le : sc.increment t ≤ (sc.side : ℝ) ^ (-η / 5))
    (hshort : ∀ v, 0 ≤ sc.shortSurvival t v) (hlong : ∀ v, 0 ≤ s.longSurvival v)
    (hG1 : ∀ j ∈ checks,
      hittingWeight sc t s (hittingVertices sc.grid (center j) (line j)) ≤ (sc.side : ℝ) ^ (η / 20)) :
    (∑ bits : sc.grid → Bool, roundLaw sc t s bits *
      (if ∃ j ∈ checks, (sc.side : ℝ) ^ (η / 10) - 1 < ((drawn sc t s (liftBits sc.grid bits) ∩
        hittingVertices sc.grid (center j) (line j)).card : ℝ) then (1 : ℝ) else 0)) ≤
      (checks.card : ℝ) * Real.exp (-((sc.side : ℝ) ^ (η / 10) - 1) + (Real.exp 1 - 1)) := by
  let failed (bits : sc.grid → Bool) (j : J) :=
    (sc.side : ℝ) ^ (η / 10) - 1 < ((drawn sc t s (liftBits sc.grid bits) ∩
      hittingVertices sc.grid (center j) (line j)).card : ℝ)
  let b := Real.exp (-((sc.side : ℝ) ^ (η / 10) - 1) + (Real.exp 1 - 1))
  calc
    _ ≤ ∑ bits : sc.grid → Bool, roundLaw sc t s bits *
          ∑ j ∈ checks, if failed bits j then (1 : ℝ) else 0 := by
      apply Finset.sum_le_sum
      intro bits _
      apply mul_le_mul_of_nonneg_left _ (roundLaw_nonneg sc t s bits hinc hshort hlong)
      change (if ∃ j ∈ checks, failed bits j then (1 : ℝ) else 0) ≤ _
      have hpos : ∀ j ∈ checks, 0 ≤ (if failed bits j then (1 : ℝ) else 0) := by
        intro j _
        split_ifs <;> norm_num
      by_cases h : ∃ j ∈ checks, failed bits j
      · rw [ite_eq_left h]
        obtain ⟨j, hj, hf⟩ := h
        simpa only [ite_eq_left hf] using (Finset.single_le_sum hpos hj)
      · rw [ite_eq_right h]
        exact Finset.sum_nonneg hpos
    _ = ∑ j ∈ checks, ∑ bits : sc.grid → Bool, roundLaw sc t s bits *
          (if failed bits j then (1 : ℝ) else 0) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ ∑ _j ∈ checks, b := Finset.sum_le_sum fun j hj =>
      eventOne_tail_le sc t s (center j) (line j) hη hn hinc hinc_le hshort hlong (hG1 j hj)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- The exponential bound used for the count test beats any fixed inverse
power. In particular the Event 1 family can absorb a polynomial union factor. -/
theorem eventually_exponential_budget {a A : ℝ} (ha : 0 < a) (hA : 0 < A) :
    ∀ᶠ n : ℝ in Filter.atTop, Real.exp (-(n ^ a - 1) + (Real.exp 1 - 1)) ≤ n ^ (-A) := by
  have hc : 0 < 1 / (2 * A) := by positivity
  have hlog := (isLittleO_log_rpow_atTop ha).bound hc
  have hlarge := (tendsto_rpow_atTop ha).eventually_ge_atTop (2 * Real.exp 1)
  filter_upwards [hlog, hlarge, Filter.eventually_gt_atTop (0 : ℝ)] with n hlogn hsize hn
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hn.le _)] at hlogn
  have hscaled := mul_le_mul_of_nonneg_left ((le_abs_self (Real.log n)).trans hlogn) hA.le
  have hhalf : A * (1 / (2 * A)) = 1 / 2 := by field_simp
  rw [← mul_assoc, hhalf] at hscaled
  rw [Real.rpow_def_of_pos hn (-A)]
  apply Real.exp_le_exp.mpr
  linarith only [hsize, hscaled]

theorem eventually_eventOne_budget {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) ^ (6 : ℝ) * Real.exp (-((n : ℝ) ^ (η / 10) - 1) + (Real.exp 1 - 1)) ≤
        (n : ℝ) ^ (-190 : ℝ) := by
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_exponential_budget (a := η / 10) (A := 196) (by positivity) (by norm_num))
  filter_upwards [h, Filter.eventually_ge_atTop (1 : ℕ)] with n hn hpos
  have hposR : (0 : ℝ) < n := by exact_mod_cast (zero_lt_one.trans_le hpos)
  calc
    _ ≤ (n : ℝ) ^ (6 : ℝ) * (n : ℝ) ^ (-196 : ℝ) :=
      mul_le_mul_of_nonneg_left hn (Real.rpow_nonneg hposR.le _)
    _ = _ := by rw [← Real.rpow_add hposR]; norm_num

/-! The geometric tests can be indexed by at most `|grid|³` triples.
Use a repeated endpoint for a singleton trace. Empty traces never fail. -/

/-- The trace in the grid of a line with two distinct defining points. -/
def lineTrace (grid : Finset Point) (a b : Point) : Finset Point :=
  grid.filter fun x => det a b x = 0

noncomputable def codedTrace (grid : Finset Point) (a b : Point) : Finset Point :=
  if a = b then {a} else lineTrace grid a b

private theorem det_zero_iff_on_two_points {o u a b x : Point} (hou : o ≠ u) (hab : a ≠ b)
    (ha : det o u a = 0) (hb : det o u b = 0) : det a b x = 0 ↔ det o u x = 0 := by
  have hparallel : (u.1 - o.1) * (b.2 - a.2) - (u.2 - o.2) * (b.1 - a.1) = 0 := by
    unfold det at ha hb
    linear_combination hb - ha
  have hshift : det o u x = (u.1 - o.1) * (x.2 - a.2) - (u.2 - o.2) * (x.1 - a.1) := by
    unfold det at ha ⊢
    linear_combination ha
  have h1 : (u.1 - o.1) * det a b x = (b.1 - a.1) * det o u x := by
    rw [hshift]
    unfold det
    linear_combination -(x.1 - a.1) * hparallel
  have h2 : (u.2 - o.2) * det a b x = (b.2 - a.2) * det o u x := by
    rw [hshift]
    unfold det
    linear_combination -(x.2 - a.2) * hparallel
  constructor
  · intro hz
    rw [hz, mul_zero] at h1 h2
    by_contra hne
    exact hab (Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp h1.symm).resolve_right hne)).symm
      (sub_eq_zero.mp ((mul_eq_zero.mp h2.symm).resolve_right hne)).symm)
  · intro hz
    rw [hz, mul_zero] at h1 h2
    by_contra hne
    exact hou (Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hne)).symm
      (sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hne)).symm)

theorem exists_codedTrace_of_nonempty (grid : Finset Point) {o u : Point} (hou : o ≠ u)
    (hne : (lineTrace grid o u).Nonempty) :
    ∃ a ∈ grid, ∃ b ∈ grid, codedTrace grid a b = lineTrace grid o u := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨hag, haLine⟩ := Finset.mem_filter.mp ha
  by_cases h : ∃ b ∈ lineTrace grid o u, a ≠ b
  · obtain ⟨b, hb, hab⟩ := h
    obtain ⟨hbg, hbLine⟩ := Finset.mem_filter.mp hb
    refine ⟨a, hag, b, hbg, ?_⟩
    rw [codedTrace, ite_eq_right hab]
    ext x
    simp only [lineTrace, Finset.mem_filter]
    exact and_congr_right fun _ => det_zero_iff_on_two_points hou hab haLine hbLine
  · refine ⟨a, hag, a, hag, ?_⟩
    rw [codedTrace, ite_eq_left rfl]
    ext x
    simp only [Finset.mem_singleton]
    constructor
    · rintro rfl
      exact ha
    · intro hx
      by_contra hxa
      exact h ⟨x, hx, Ne.symm hxa⟩

noncomputable def codedChecks (grid centers : Finset Point) : Finset (Point × Point × Point) :=
  ((centers ∩ grid).product (grid.product grid)).filter
    fun j => j.1 ∉ codedTrace grid j.2.1 j.2.2

theorem codedChecks_card_le (grid centers : Finset Point) :
    (codedChecks grid centers).card ≤ grid.card ^ 3 := by
  unfold codedChecks
  have h := Finset.card_le_card (Finset.inter_subset_right (s₁ := centers) (s₂ := grid))
  calc
    _ ≤ ((centers ∩ grid).product (grid.product grid)).card := Finset.card_filter_le _ _
    _ = (centers ∩ grid).card * (grid.card * grid.card) := by
      change ((centers ∩ grid) ×ˢ (grid ×ˢ grid)).card = _
      rw [Finset.card_product, Finset.card_product]
    _ ≤ grid.card * (grid.card * grid.card) := Nat.mul_le_mul_right _ h
    _ = _ := by ring

theorem standardGrid_codedChecks_card_le (n : ℕ) (centers : Finset Point) :
    (codedChecks (RawNibbleTarget.grid n) centers).card ≤ n ^ 6 := by
  apply (codedChecks_card_le _ _).trans
  have hcard : (RawNibbleTarget.grid n).card = n ^ 2 := by
    simp [RawNibbleTarget.grid, pow_two]
  rw [hcard, ← pow_mul]

private theorem hittingVertices_mono (grid : Finset Point) (center : Point)
    {L K : Finset Point} (hLK : L ⊆ K) :
    hittingVertices grid center L ⊆ hittingVertices grid center K := by
  intro v hv
  obtain ⟨hvg, hvc, w, hw, hdet⟩ := Finset.mem_filter.mp hv
  exact Finset.mem_filter.mpr ⟨hvg, hvc, w, hLK hw, hdet⟩

private theorem hittingWeight_mono (sc : Schedule) (t : ℕ) (s : State)
    {B C : Finset Point} (hBC : B ⊆ C)
    (hshort : ∀ v, 0 ≤ sc.shortSurvival t v) (hlong : ∀ v, 0 ≤ s.longSurvival v) :
    hittingWeight sc t s B ≤ hittingWeight sc t s C := by
  unfold hittingWeight eligible
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun v _ _ => ?_)
  · intro v hv
    obtain ⟨hvc, hB⟩ := Finset.mem_inter.mp hv
    exact Finset.mem_inter.mpr ⟨hvc, hBC hB⟩
  · exact div_nonneg zero_le_one
      (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hshort v) (hlong v)))

private theorem exists_line_not_through_center {a v : Point} (hav : a ≠ v) :
    ∃ b, det a b v ≠ 0 := by
  by_cases h : a.1 = v.1
  · have h₂ : v.2 ≠ a.2 := fun h₂ => hav (Prod.ext h h₂.symm)
    refine ⟨(a.1 + 1, a.2), ?_⟩
    simpa [det, sub_eq_zero] using h₂
  · refine ⟨(a.1, a.2 + 1), ?_⟩
    simpa [det, sub_eq_zero] using h

private theorem selected_check_G1 (sc : Schedule) (t : ℕ) (s : State) (centers : Finset Point)
    (cap : ℝ) (hshort : ∀ v, 0 ≤ sc.shortSurvival t v) (hlong : ∀ v, 0 ≤ s.longSurvival v)
    (hG1 : ∀ v ∈ centers, ∀ a b, det a b v ≠ 0 →
      hittingWeight sc t s (hittingVertices sc.grid v (lineTrace sc.grid a b)) ≤ cap)
    (j : Point × Point × Point) (hj : j ∈ codedChecks sc.grid centers) :
    hittingWeight sc t s (hittingVertices sc.grid j.1 (codedTrace sc.grid j.2.1 j.2.2)) ≤ cap := by
  rcases j with ⟨v, a, b⟩
  change hittingWeight sc t s (hittingVertices sc.grid v (codedTrace sc.grid a b)) ≤ cap
  have h := Finset.mem_filter.mp hj
  have hv : v ∈ centers := (Finset.mem_inter.mp (Finset.mem_product.mp h.1).1).1
  have hA : a ∈ sc.grid := (Finset.mem_product.mp (Finset.mem_product.mp h.1).2).1
  have hvGrid : v ∈ sc.grid := (Finset.mem_inter.mp (Finset.mem_product.mp h.1).1).2
  have hOff : v ∉ codedTrace sc.grid a b := h.2
  by_cases hab : a = b
  · have hav : a ≠ v := by
      intro ha
      rw [codedTrace, ite_eq_left hab] at hOff
      exact hOff (Finset.mem_singleton.mpr ha.symm)
    obtain ⟨c, hc⟩ := exists_line_not_through_center hav
    have hsub : codedTrace sc.grid a b ⊆ lineTrace sc.grid a c := by
      rw [codedTrace, ite_eq_left hab]
      apply Finset.singleton_subset_iff.mpr
      exact Finset.mem_filter.mpr ⟨hA, by simp [det]⟩
    exact (hittingWeight_mono sc t s (hittingVertices_mono sc.grid v hsub) hshort hlong).trans
      (hG1 v hv a c hc)
  · rw [codedTrace, ite_eq_right hab] at hOff ⊢
    exact hG1 v hv a b fun hz => hOff (Finset.mem_filter.mpr ⟨hvGrid, hz⟩)

private theorem hittingVertices_empty (grid : Finset Point) (v : Point) :
    hittingVertices grid v ∅ = ∅ := by
  ext x
  simp [hittingVertices]

/-- Event 1 quantifies over all lattice lines avoiding each selected
vertex. Only the line trace in the grid matters. The bound on their tests
here does not assume a finite family of input line descriptions. -/
theorem geometric_eventOne_failure_le (sc : Schedule) (t : ℕ) (s : State)
    (centers : Finset Point) {η : ℝ} (hη : 0 < η) (hn : 1 ≤ sc.side)
    (hgrid : sc.grid = RawNibbleTarget.grid sc.side) (hprotected : centers ⊆ sc.grid)
    (hinc : 0 ≤ sc.increment t) (hinc_le : sc.increment t ≤ (sc.side : ℝ) ^ (-η / 5))
    (hshort : ∀ v, 0 ≤ sc.shortSurvival t v) (hlong : ∀ v, 0 ≤ s.longSurvival v)
    (hG1 : ∀ v ∈ centers, ∀ a b, det a b v ≠ 0 →
      hittingWeight sc t s (hittingVertices sc.grid v (lineTrace sc.grid a b)) ≤
        (sc.side : ℝ) ^ (η / 20)) :
    (∑ bits : sc.grid → Bool, roundLaw sc t s bits * (if ∃ v ∈ centers, ∃ a b, det a b v ≠ 0 ∧
      (sc.side : ℝ) ^ (η / 10) - 1 < ((drawn sc t s (liftBits sc.grid bits) ∩
        hittingVertices sc.grid v (lineTrace sc.grid a b)).card : ℝ) then (1 : ℝ) else 0)) ≤
      (sc.side : ℝ) ^ (6 : ℝ) * Real.exp (-((sc.side : ℝ) ^ (η / 10) - 1) + (Real.exp 1 - 1)) := by
  let checks := codedChecks sc.grid centers
  let center : Point × Point × Point → Point := Prod.fst
  let line (j : Point × Point × Point) := codedTrace sc.grid j.2.1 j.2.2
  let threshold := (sc.side : ℝ) ^ (η / 10) - 1
  let W (bits : sc.grid → Bool) := drawn sc t s (liftBits sc.grid bits)
  have hnR : (1 : ℝ) ≤ sc.side := by exact_mod_cast hn
  have hth : 0 ≤ threshold := sub_nonneg.mpr (Real.one_le_rpow hnR (by positivity))
  have hcover (bits : sc.grid → Bool)
      (h : ∃ v ∈ centers, ∃ a b, det a b v ≠ 0 ∧ threshold <
        ((W bits ∩ hittingVertices sc.grid v (lineTrace sc.grid a b)).card : ℝ)) :
      ∃ j ∈ checks, threshold < ((W bits ∩ hittingVertices sc.grid (center j) (line j)).card : ℝ) := by
    obtain ⟨v, hv, a, b, hOff, hfail⟩ := h
    have hab : a ≠ b := by
      rintro rfl
      exact hOff (by simp [det])
    have hne : (lineTrace sc.grid a b).Nonempty := by
      by_contra hn
      have hE := Finset.not_nonempty_iff_eq_empty.mp hn
      rw [hE, hittingVertices_empty, Finset.inter_empty, Finset.card_empty, Nat.cast_zero] at hfail
      exact (not_lt_of_ge hth hfail)
    obtain ⟨x, hx, y, hy, heq⟩ := exists_codedTrace_of_nonempty sc.grid hab hne
    have hcheck : (v, x, y) ∈ checks := by
      unfold checks codedChecks
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_inter.mpr ⟨hv, hprotected hv⟩, Finset.mem_product.mpr ⟨hx, hy⟩⟩, ?_⟩
      change v ∉ codedTrace sc.grid x y
      rw [heq]
      exact fun h => hOff (Finset.mem_filter.mp h).2
    refine ⟨(v, x, y), hcheck, ?_⟩
    simpa only [center, line, heq] using hfail
  have hG1checks : ∀ j ∈ checks, hittingWeight sc t s (hittingVertices sc.grid (center j) (line j)) ≤
      (sc.side : ℝ) ^ (η / 20) :=
    selected_check_G1 sc t s centers _ hshort hlong hG1
  have htail := eventOne_union_tail_le checks center line sc t s hη hn hinc hinc_le hshort hlong hG1checks
  have hcard : (checks.card : ℝ) ≤ (sc.side : ℝ) ^ (6 : ℝ) := by
    have hN : checks.card ≤ sc.side ^ 6 := by
      dsimp [checks]
      rw [hgrid]
      exact standardGrid_codedChecks_card_le sc.side centers
    rw [show (6 : ℝ) = (6 : ℕ) by norm_num, Real.rpow_natCast]
    exact_mod_cast hN
  calc
    _ ≤ _ := ?_
    _ ≤ _ := htail.trans (mul_le_mul_of_nonneg_right hcard (Real.exp_nonneg _))
  apply Finset.sum_le_sum
  intro bits _
  apply mul_le_mul_of_nonneg_left _ (roundLaw_nonneg sc t s bits hinc hshort hlong)
  change (if ∃ v ∈ centers, ∃ a b, det a b v ≠ 0 ∧ threshold <
      ((W bits ∩ hittingVertices sc.grid v (lineTrace sc.grid a b)).card : ℝ) then (1 : ℝ) else 0) ≤
    if ∃ j ∈ checks, threshold < ((W bits ∩ hittingVertices sc.grid (center j) (line j)).card : ℝ)
      then (1 : ℝ) else 0
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact (h2 (hcover bits h1)).elim
  · norm_num
  · exact le_rfl

/-- The conditional mass of failure of Event 1 under the draw from this state. -/
noncomputable def geometricFailureMass (sc : Schedule) (t : ℕ) (s : State)
    (centers : Finset Point) (η : ℝ) : ℝ :=
  ∑ bits : sc.grid → Bool, roundLaw sc t s bits * (if ∃ v ∈ centers, ∃ a b, det a b v ≠ 0 ∧
    (sc.side : ℝ) ^ (η / 10) - 1 < ((drawn sc t s (liftBits sc.grid bits) ∩
      hittingVertices sc.grid v (lineTrace sc.grid a b)).card : ℝ) then (1 : ℝ) else 0)

private theorem expectationFrom_le_const (sc : Schedule) (reward : State → ℝ) (B : ℝ)
    (hinc : ∀ t, 0 ≤ sc.increment t) (hshort : ∀ t v, 0 ≤ sc.shortSurvival t v)
    (hreward : ∀ s, (∀ v, 0 ≤ s.longSurvival v) → reward s ≤ B) (n t : ℕ) (s : State)
    (hs : ∀ v, 0 ≤ s.longSurvival v) : expectationFrom sc reward n t s ≤ B := by
  induction n generalizing t s with
  | zero => exact hreward s hs
  | succ n ih =>
    calc
      _ ≤ ∑ bits : sc.grid → Bool, roundLaw sc t s bits * B := by
        apply Finset.sum_le_sum
        intro bits _
        exact mul_le_mul_of_nonneg_left
          (ih (t + 1) (transition sc t s bits) (transition_longSurvival_nonneg sc t s hs bits))
          (roundLaw_nonneg sc t s bits (hinc t) (hshort t) hs)
      _ = B := by rw [← Finset.sum_mul, roundLaw_sum, one_mul]

/-- Accumulate Event 1's failure mass over all rounds for which the preceding
state satisfies the required hitting cap. The conditional bounds are
integrated under the actual adaptive past-state law. -/
theorem accumulated_eventOne_failure_le (sc : Schedule) (R : ℕ)
    (preGood : ℕ → State → Prop) (centers : ℕ → State → Finset Point) {η : ℝ}
    (hη : 0 < η) (hn : 1 ≤ sc.side) (hgrid : sc.grid = RawNibbleTarget.grid sc.side)
    (hinc : ∀ t, 0 ≤ sc.increment t) (hshort : ∀ t v, 0 ≤ sc.shortSurvival t v)
    (hinc_le : ∀ t < R, sc.increment t ≤ (sc.side : ℝ) ^ (-η / 5))
    (hCenters : ∀ t < R, ∀ s, preGood t s → centers t s ⊆ sc.grid)
    (hG1 : ∀ t < R, ∀ s, preGood t s → ∀ v ∈ centers t s, ∀ a b, det a b v ≠ 0 →
      hittingWeight sc t s (hittingVertices sc.grid v (lineTrace sc.grid a b)) ≤
        (sc.side : ℝ) ^ (η / 20)) :
    (∑ t ∈ Finset.range R, expectationFrom sc
      (fun s => if preGood t s then geometricFailureMass sc t s (centers t s) η else 0) t 0 initial) ≤
      (R : ℝ) * ((sc.side : ℝ) ^ (6 : ℝ) *
        Real.exp (-((sc.side : ℝ) ^ (η / 10) - 1) + (Real.exp 1 - 1))) := by
  let B := (sc.side : ℝ) ^ (6 : ℝ) *
    Real.exp (-((sc.side : ℝ) ^ (η / 10) - 1) + (Real.exp 1 - 1))
  calc
    _ ≤ ∑ _t ∈ Finset.range R, B := by
      apply Finset.sum_le_sum
      intro t ht
      have htR := Finset.mem_range.mp ht
      apply expectationFrom_le_const sc _ B hinc hshort _ t 0 initial (fun _ => zero_le_one)
      intro s hs
      by_cases hg : preGood t s
      · rw [ite_eq_left hg]
        exact geometric_eventOne_failure_le sc t s (centers t s) hη hn hgrid
          (hCenters t htR s hg) (hinc t) (hinc_le t htR) (hshort t) hs (hG1 t htR s hg)
      · rw [ite_eq_right hg]
        exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.exp_nonneg _)
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end NibbleGammaEventOne

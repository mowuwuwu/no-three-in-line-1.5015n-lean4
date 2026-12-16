import NibbleShortSurvivalClosure
import NibbleConcreteG3G4Closure

/-! Concrete short-direction clock horizon, harmonic drift, and Radon square-load
closures on `certifiedPlan cutoff0 eta0 n`:
1. `certifiedPlan_clock_le_U`: uniform bound `clock (load ...) ≤ 2 * log (1 / cShortGap)`.
2. `certifiedPlan_short_direction_harmonic_drift`: specializes
   `NibbleMartingaleAssembly.short_direction_harmonic_step_abs_error` to `certifiedPlan`.
3. `certifiedPlan_radon_square_load_le`: bounds `∑ d ∈ D_med, load^2` by
   `16 * densityBound0^2 * (Real.log (aStar0 n) + 1)`. -/

open GridLineSupports RawNibbleProcess RawNibbleLaw
open NibbleClockWeights NibbleDirectionSupports NibblePhiBounds
open NibbleConcreteInstantiation CertificateScheduleSetup
open NibbleMedDirectionBudget NibbleConcreteG1G2G3G4Defs
open NibbleCertifiedLineLoad NibbleShortSurvivalClosure NibbleMartingaleAssembly
open NibblePlanBounds NibblePlanSubdivision NibbleRectanglePlan
open CertificateLeafPartition CertificateRectangleSchedule
open ClockTaylorBound NibbleHarmonicStep Bench.Tier1ODE
open Filter
open scoped BigOperators Classical

namespace NibbleClockHorizonClosure

noncomputable def UShort : ℝ := 2 * Real.log (1 / cShortGap)

private theorem certifiedPlan_increment_nonneg (A : ℕ) (η : ℝ) (n j : ℕ) :
    0 ≤ (certifiedPlan A η n).increment j :=
  makePlan_increment_nonneg n A _
    (all_round_densities_nonneg _ _ (latticeStages_density_nonneg _ n (stages_density_nonneg fullLeaves))) j

private theorem plan_clock_le_U (plan : Plan) (v d : Point) (t : ℕ)
    (hinc : ∀ j < t, 0 ≤ plan.increment j)
    (hgap : load plan v d t ≤ 2 - 2 * cShortGap) :
    clock (load plan v d t) ≤ UShort := by
  have hload0 : 0 ≤ load plan v d t := load_nonneg plan v d t hinc
  have hle := clock_le_two_log_inv hload0 cShortGap_pos cShortGap_le_one hgap
  rw [← one_div] at hle
  exact hle

theorem certifiedPlan_clock_le_U_at (A n t : ℕ) (hA : 20000 ≤ A) (hn : A ≤ n)
    (v d : Point) (hsize : directionSize d ≤ A) (hprim : Int.gcd d.1 d.2 = 1)
    (horient : 0 < d.1 ∨ d = (0, 1)) :
    clock (load (certifiedPlan A eta0 n) v d t) ≤ UShort :=
  plan_clock_le_U _ v d t
    (fun j _ => certifiedPlan_increment_nonneg A eta0 n j)
    (certifiedPlan_load_le_gap_at hA hn v d (mem_shortDirections_iff.mpr ⟨hsize, hprim, horient⟩))

theorem certifiedPlan_clock_le_U {n t : ℕ} (hn : cutoff0 ≤ n) (v d : Point)
    (hsize : directionSize d ≤ cutoff0) (hprim : Int.gcd d.1 d.2 = 1)
    (horient : 0 < d.1 ∨ d = (0, 1)) :
    clock (load (certifiedPlan cutoff0 eta0 n) v d t) ≤ UShort :=
  certifiedPlan_clock_le_U_at cutoff0 n t (by norm_num [cutoff0]) hn v d hsize hprim horient

private theorem certifiedPlan_short_direction_harmonic_drift_at
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A n t horizonRound : ℕ) (hA : 20000 ≤ A) (hn : A ≤ n) (ht : t + 1 ≤ horizonRound)
    (x d : Point) (hsize : directionSize d ≤ A) (hprim : Int.gcd d.1 d.2 = 1)
    (horient : 0 < d.1 ∨ d = (0, 1))
    (p : ι → Set.Icc (0 : ℝ) 1) (C : Finset ι) (s : ℕ) (hs : s < 2)
    {delta : ℝ}
    (hdelta : |∑ z ∈ C, (p z : ℝ) -
        ((certifiedPlan A eta0 n).increment t *
          ((lineVertices ((certifiedPlan A eta0 n).grid ∩
            (certifiedPlan A eta0 n).rectangle t) x d).card : ℝ) /
          (certifiedPlan A eta0 n).side) /
          psi (clock (load (certifiedPlan A eta0 n) x d t))| ≤ delta) :
    let plan := certifiedPlan A eta0 n
    let u := clock (load plan x d t)
    let v := clock (load plan x d (t + 1))
    let horizon := clock (load plan x d horizonRound)
    let m := ∑ z ∈ C, (p z : ℝ)
    let dload := plan.increment t *
      ((lineVertices (plan.grid ∩ plan.rectangle t) x d).card : ℝ) / plan.side
    |(∑ ω : ι → Bool, PrefixBernoulli.law (fun z => (p z : ℝ)) ω *
        (NoThreeInLine.HarmonicLine.harmonic (s + hits C ω) v horizon * (psi u / psi v))) -
      NoThreeInLine.HarmonicLine.harmonic s u horizon| ≤
      (1 + UShort) * Real.exp UShort * (2 * m ^ 2 + (2 + (v - u)) * (delta + dload ^ 2 / cShortGap ^ 3)) := by
  have hinc : ∀ j < horizonRound, 0 ≤ (certifiedPlan A eta0 n).increment j :=
    fun j _ => certifiedPlan_increment_nonneg A eta0 n j
  have hgap : load (certifiedPlan A eta0 n) x d horizonRound ≤ 2 - 2 * cShortGap :=
    certifiedPlan_load_le_gap_at hA hn x d (mem_shortDirections_iff.mpr ⟨hsize, hprim, horient⟩)
  have hU : clock (load (certifiedPlan A eta0 n) x d horizonRound) ≤ UShort :=
    certifiedPlan_clock_le_U_at A n horizonRound hA hn x d hsize hprim horient
  exact short_direction_harmonic_step_abs_error
    (certifiedPlan A eta0 n) x d t horizonRound
    p C s hs cShortGap_pos ht hinc hgap hU hdelta

theorem certifiedPlan_short_direction_harmonic_drift
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n t horizonRound : ℕ} (hn : cutoff0 ≤ n) (ht : t + 1 ≤ horizonRound)
    (x d : Point) (hsize : directionSize d ≤ cutoff0) (hprim : Int.gcd d.1 d.2 = 1)
    (horient : 0 < d.1 ∨ d = (0, 1))
    (p : ι → Set.Icc (0 : ℝ) 1) (C : Finset ι) (s : ℕ) (hs : s < 2)
    {delta : ℝ}
    (hdelta : |∑ z ∈ C, (p z : ℝ) -
        ((certifiedPlan cutoff0 eta0 n).increment t *
          ((lineVertices ((certifiedPlan cutoff0 eta0 n).grid ∩
            (certifiedPlan cutoff0 eta0 n).rectangle t) x d).card : ℝ) /
          (certifiedPlan cutoff0 eta0 n).side) /
          psi (clock (load (certifiedPlan cutoff0 eta0 n) x d t))| ≤ delta) :
    let plan := certifiedPlan cutoff0 eta0 n
    let u := clock (load plan x d t)
    let v := clock (load plan x d (t + 1))
    let horizon := clock (load plan x d horizonRound)
    let m := ∑ z ∈ C, (p z : ℝ)
    let dload := plan.increment t *
      ((lineVertices (plan.grid ∩ plan.rectangle t) x d).card : ℝ) / plan.side
    |(∑ ω : ι → Bool, PrefixBernoulli.law (fun z => (p z : ℝ)) ω *
        (NoThreeInLine.HarmonicLine.harmonic (s + hits C ω) v horizon * (psi u / psi v))) -
      NoThreeInLine.HarmonicLine.harmonic s u horizon| ≤
      (1 + UShort) * Real.exp UShort * (2 * m ^ 2 + (2 + (v - u)) * (delta + dload ^ 2 / cShortGap ^ 3)) :=
  certifiedPlan_short_direction_harmonic_drift_at cutoff0 n t horizonRound (by norm_num [cutoff0]) hn ht x d
    hsize hprim horient p C s hs hdelta

private theorem inv_nat_sum_Ioc_le_log_add_one (a b : ℕ) (ha : 1 ≤ a) :
    (∑ k ∈ Finset.Ioc a b, (1 : ℝ) / (k : ℝ)) ≤ Real.log (max a b : ℝ) + 1 := by
  by_cases hab : a ≤ b
  · have hmax : (max a b : ℝ) = (b : ℝ) := by exact_mod_cast max_eq_right hab
    rw [hmax]
    have hle : (∑ k ∈ Finset.Ioc a b, (1 : ℝ) / (k : ℝ)) ≤
        ∑ k ∈ Finset.Icc 1 b, (1 : ℝ) / (k : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => by positivity)
      intro k hk
      rcases Finset.mem_Ioc.mp hk with ⟨hk1, hk2⟩
      exact Finset.mem_Icc.mpr ⟨ha.trans hk1.le, hk2⟩
    have hharm : (∑ k ∈ Finset.Icc 1 b, (1 : ℝ) / (k : ℝ)) ≤ Real.log (b : ℝ) + 1 := by
      -- Standard integral comparison: for k ≥ 2, 1/k ≤ ∫_{k-1}^k 1/x dx = log k - log (k-1)
      clear hle hab hmax
      induction b with
      | zero => simp
      | succ m ih =>
        by_cases hm : m = 0
        · subst hm; simp
        · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
          have hsucc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
            ext k
            simp only [Finset.mem_Icc, Finset.mem_insert]
            omega
          rw [hsucc, Finset.sum_insert (by simp)]
          have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
            have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
            have hinv : (1 : ℝ) - (m : ℝ) / ((m : ℝ) + 1) ≤ Real.log (((m : ℝ) + 1) / (m : ℝ)) := by
              have h := Real.one_sub_inv_le_log_of_pos (show 0 < ((m : ℝ) + 1) / (m : ℝ) by positivity)
              simpa [inv_div] using h
            have hlog_eq : Real.log (((m : ℝ) + 1) / (m : ℝ)) = Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
              rw [Real.log_div (by positivity) hmR.ne']
              push_cast
              rfl
            have hsub_eq : (1 : ℝ) - (m : ℝ) / ((m : ℝ) + 1) = (1 : ℝ) / ((m + 1 : ℕ) : ℝ) := by
              have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; rfl
              rw [hcast]
              field_simp [(by positivity : (m : ℝ) + 1 ≠ 0)]
              ring
            linarith [hinv, hlog_eq, hsub_eq]
          linarith
    exact hle.trans hharm
  · have hIoc : Finset.Ioc a b = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hIoc, Finset.sum_empty]
    have hmax : (1 : ℝ) ≤ (max a b : ℝ) := by exact_mod_cast ha.trans (le_max_left a b)
    linarith [Real.log_nonneg hmax]

private theorem certifiedPlan_radon_square_load_le_at (A : ℕ) {n : ℕ} (hA : 1 ≤ A) (hn : 1 ≤ n)
    (q : ℕ) (v : Point) :
    (∑ d ∈ (shortDirections (aStar0 n)).filter (fun d => A < directionSize d),
      load (certifiedPlan A eta0 n) v d q ^ 2) ≤
      16 * densityBound0 ^ 2 * (Real.log (max A (aStar0 n) : ℝ) + 1) := by
  have hB : 0 ≤ densityBound0 := by norm_num [densityBound0]
  calc
    (∑ d ∈ (shortDirections (aStar0 n)).filter (fun d => A < directionSize d),
        load (certifiedPlan A eta0 n) v d q ^ 2)
        ≤ ∑ d ∈ (shortDirections (aStar0 n)).filter (fun d => A < directionSize d),
            (2 * densityBound0 / (directionSize d : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum fun d hd => ?_
          obtain ⟨hdA, ha⟩ := Finset.mem_filter.mp hd
          obtain ⟨hsize, hprim, _⟩ := mem_shortDirections_iff.mp hdA
          have hinc : ∀ j < q, 0 ≤ (certifiedPlan A eta0 n).increment j :=
            fun j _ => certifiedPlan_increment_nonneg A eta0 n j
          have hload0 := load_nonneg (certifiedPlan A eta0 n) v d q hinc
          have hle := certifiedPlan_line_load_le A eta0 n q v d hprim
            ((Nat.zero_le A).trans_lt ha) (hsize.trans (aStar0_le_side hn))
          exact pow_le_pow_left₀ hload0 hle 2
    _ ≤ ∑ a ∈ Finset.Ioc A (aStar0 n), 4 * (a : ℝ) * (2 * densityBound0 / (a : ℝ)) ^ 2 :=
        med_shell_sum_le (aStar0 n) A _ (fun _ _ => by positivity)
    _ = (16 * densityBound0 ^ 2) * ∑ a ∈ Finset.Ioc A (aStar0 n), (1 : ℝ) / (a : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a ha => ?_
        have ha0 : 0 < a := (Nat.zero_le A).trans_lt (Finset.mem_Ioc.mp ha).1
        have haR : (a : ℝ) ≠ 0 := by exact_mod_cast ha0.ne'
        field_simp [haR]
        ring
    _ ≤ 16 * densityBound0 ^ 2 * (Real.log (max A (aStar0 n) : ℝ) + 1) := by
        refine mul_le_mul_of_nonneg_left (inv_nat_sum_Ioc_le_log_add_one A (aStar0 n) hA) ?_
        positivity

theorem certifiedPlan_radon_square_load_le {n : ℕ} (hn : 1 ≤ n) (q : ℕ) (v : Point) :
    (∑ d ∈ (shortDirections (aStar0 n)).filter (fun d => cutoff0 < directionSize d),
      load (certifiedPlan cutoff0 eta0 n) v d q ^ 2) ≤
      16 * densityBound0 ^ 2 * (Real.log (max cutoff0 (aStar0 n) : ℝ) + 1) :=
  certifiedPlan_radon_square_load_le_at cutoff0 (by norm_num [cutoff0]) hn q v

end NibbleClockHorizonClosure

import NibbleDirectionIndependence
import NibbleOverlapFactors

/-! Finite Bernoulli estimates used to separate two overlapping vertex weights. -/

open PrefixBernoulli NibbleDirectionIndependence
open scoped BigOperators Classical

namespace NibbleRoundDriftProbability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def expect (p : ι → ℝ) (f : (ι → Bool) → ℝ) : ℝ :=
  ∑ bits, law p bits * f bits

theorem law_nonneg (p : ι → ℝ) (h₀ : ∀ z, 0 ≤ p z) (h₁ : ∀ z, p z ≤ 1)
    (bits : ι → Bool) : 0 ≤ law p bits := by
  simpa [kernel, coordinate, law] using kernel_nonneg p ∅ (fun _ => false) bits h₀ h₁

theorem expect_const (p : ι → ℝ) (c : ℝ) : expect p (fun _ => c) = c := by
  have h := kernel_sum p ∅ (fun _ => false)
  simp only [kernel, coordinate, Finset.notMem_empty, ↓reduceIte] at h
  change (∑ bits, law p bits) = 1 at h
  rw [expect, ← Finset.sum_mul, h, one_mul]

theorem expect_mono (p : ι → ℝ) (h₀ : ∀ z, 0 ≤ p z) (h₁ : ∀ z, p z ≤ 1)
    {f g : (ι → Bool) → ℝ} (h : ∀ bits, f bits ≤ g bits) : expect p f ≤ expect p g :=
  Finset.sum_le_sum fun bits _ => mul_le_mul_of_nonneg_left (h bits) (law_nonneg p h₀ h₁ bits)

theorem expect_sub (p : ι → ℝ) (f g : (ι → Bool) → ℝ) :
    expect p f - expect p g = expect p (fun bits => f bits - g bits) := by
  simp [expect, Finset.sum_sub_distrib, mul_sub]

theorem expect_mul_const (p : ι → ℝ) (f : (ι → Bool) → ℝ) (c : ℝ) :
    expect p (fun bits => f bits * c) = expect p f * c := by
  simp [expect, Finset.sum_mul, mul_assoc]

theorem expect_const_mul (p : ι → ℝ) (f : (ι → Bool) → ℝ) (c : ℝ) :
    expect p (fun bits => c * f bits) = c * expect p f := by
  simpa only [mul_comm c] using expect_mul_const p f c

theorem expect_sum {J : Type*} (p : ι → ℝ) (S : Finset J) (f : J → (ι → Bool) → ℝ) :
    expect p (fun bits => ∑ j ∈ S, f j bits) = ∑ j ∈ S, expect p (f j) := by
  unfold expect
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

theorem abs_expect_sub_le (p : ι → ℝ) (h₀ : ∀ z, 0 ≤ p z) (h₁ : ∀ z, p z ≤ 1)
    {f g cost : (ι → Bool) → ℝ} (h : ∀ bits, |f bits - g bits| ≤ cost bits) :
    |expect p f - expect p g| ≤ expect p cost := by
  rw [expect_sub, expect, expect]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun bits _ => ?_)
  rw [abs_mul, abs_of_nonneg (law_nonneg p h₀ h₁ bits)]
  exact mul_le_mul_of_nonneg_left (h bits) (law_nonneg p h₀ h₁ bits)

theorem expect_bit (p : ι → ℝ) (z : ι) : expect p (fun bits => bit (bits z)) = p z := by
  simpa [expect, kernel, coordinate, law, mean] using kernel_single p ∅ (fun _ => false) z

theorem expect_bit_mul_bit (p : ι → ℝ) {z w : ι} (hne : z ≠ w) :
    expect p (fun bits => bit (bits z) * bit (bits w)) = p z * p w := by
  simpa [expect, kernel, coordinate, law, mean] using kernel_pair p ∅ (fun _ => false) hne

theorem expect_hitCount (p : ι → ℝ) (S : Finset ι) :
    expect p (fun bits => ∑ z ∈ S, bit (bits z)) = ∑ z ∈ S, p z := by
  rw [expect_sum]
  apply Finset.sum_congr rfl
  intro z _
  exact expect_bit p z

theorem bit_nonneg (b : Bool) : 0 ≤ bit b := by cases b <;> norm_num [bit]

omit [Fintype ι] [DecidableEq ι] in
theorem one_le_hitCount_of_true {S : Finset ι} {bits : ι → Bool} {z : ι}
    (hz : z ∈ S) (hbit : bits z = true) : 1 ≤ ∑ y ∈ S, bit (bits y) := by
  have h := Finset.single_le_sum (f := fun y => bit (bits y)) (fun y _ => bit_nonneg (bits y)) hz
  simpa [bit, hbit] using h

/-- The correlation between two bounded local weights is at most twice their
joint range times the chance that a coordinate read by both is selected. -/
theorem abs_expect_mul_sub_le_overlap (p : ι → ℝ) (h₀ : ∀ z, 0 ≤ p z) (h₁ : ∀ z, p z ≤ 1)
    (S T : Finset ι) {f g : (ι → Bool) → ℝ} {F G : ℝ} (hf : IsLocal S f) (hg : IsLocal T g)
    (hf_range : ∀ bits, f bits ∈ Set.Icc 0 F) (hg_range : ∀ bits, g bits ∈ Set.Icc 0 G) :
    |expect p (fun bits => f bits * g bits) - expect p f * expect p g| ≤
      2 * F * G * (∑ z ∈ S ∩ T, p z) := by
  let g₀ (bits : ι → Bool) := g (fun z => if z ∈ S then false else bits z)
  have hlocal : IsLocal (T \ S) g₀ := by
    intro a b hab
    apply hg
    intro z hz
    by_cases hs : z ∈ S
    · simp [hs]
    · simp [hs, hab z (Finset.mem_sdiff.mpr ⟨hz, hs⟩)]
  have hdisj : Disjoint S (T \ S) := by
    exact Finset.disjoint_left.mpr fun _ hs ht => (Finset.mem_sdiff.mp ht).2 hs
  have hfactor : expect p (fun bits => f bits * g₀ bits) = expect p f * expect p g₀ :=
    law_expect_mul_of_disjoint p S (T \ S) f g₀ hdisj hf hlocal
  let N (bits : ι → Bool) := ∑ z ∈ S ∩ T, bit (bits z)
  have h0F : 0 ≤ F := (hf_range (fun _ => false)).1.trans (hf_range (fun _ => false)).2
  have h0G : 0 ≤ G := (hg_range (fun _ => false)).1.trans (hg_range (fun _ => false)).2
  have hd (bits : ι → Bool) : |g bits - g₀ bits| ≤ G * N bits := by
    by_cases h : ∃ z ∈ S ∩ T, bits z = true
    · obtain ⟨z, hz, hb⟩ := h
      have hcount : 1 ≤ N bits := one_le_hitCount_of_true hz hb
      have hr := hg_range bits
      have hr₀ := hg_range (fun z => if z ∈ S then false else bits z)
      have hsmall : |g bits - g₀ bits| ≤ G := by
        change 0 ≤ g₀ bits ∧ g₀ bits ≤ G at hr₀
        rw [abs_le]
        exact ⟨by linarith only [hr.1, hr₀.2], by linarith only [hr.2, hr₀.1]⟩
      exact hsmall.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hcount h0G)
    · have heq : g bits = g₀ bits := by
        apply hg
        intro z hz
        by_cases hs : z ∈ S
        · cases hb : bits z
          · simp [hs]
          · exact (h ⟨z, Finset.mem_inter.mpr ⟨hs, hz⟩, hb⟩).elim
        · simp [hs]
      rw [heq, sub_self, abs_zero]
      exact mul_nonneg h0G (Finset.sum_nonneg fun z _ => bit_nonneg (bits z))
  have hexp : |expect p g - expect p g₀| ≤ G * (∑ z ∈ S ∩ T, p z) := by
    have h := abs_expect_sub_le p h₀ h₁ hd
    rwa [expect_const_mul, expect_hitCount] at h
  have hexpMul : |expect p (fun bits => f bits * g bits) -
      expect p (fun bits => f bits * g₀ bits)| ≤ (F * G) * (∑ z ∈ S ∩ T, p z) := by
    have hterm (bits : ι → Bool) : |f bits * g bits - f bits * g₀ bits| ≤ (F * G) * N bits := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (hf_range bits).1, mul_assoc]
      exact mul_le_mul (hf_range bits).2 (hd bits) (abs_nonneg _) h0F
    have h := abs_expect_sub_le p h₀ h₁ hterm
    rwa [expect_const_mul, expect_hitCount] at h
  have hF : expect p f ∈ Set.Icc 0 F := by
    constructor
    · rw [← expect_const p 0]
      exact expect_mono p h₀ h₁ fun bits => (hf_range bits).1
    · rw [← expect_const p F]
      exact expect_mono p h₀ h₁ fun bits => (hf_range bits).2
  calc
    _ ≤ |expect p (fun bits => f bits * g bits) - expect p (fun bits => f bits * g₀ bits)| +
        |expect p f * expect p g₀ - expect p f * expect p g| := by
      rw [← hfactor]
      exact abs_sub_le _ _ _
    _ ≤ (F * G) * (∑ z ∈ S ∩ T, p z) + F * (G * (∑ z ∈ S ∩ T, p z)) := by
      refine add_le_add hexpMul ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg hF.1, abs_sub_comm]
      exact mul_le_mul hF.2 hexp (abs_nonneg _) h0F
    _ = _ := by ring

private theorem abs_mul_sub_mul_le {a b c d F G X Y : ℝ}
    (ha : a ∈ Set.Icc 0 F) (hd : d ∈ Set.Icc 0 G)
    (hx : |a - c| ≤ X) (hy : |b - d| ≤ Y) :
    |a * b - c * d| ≤ F * Y + G * X := by
  calc
    _ = |a * (b - d) + d * (a - c)| := by congr 1; ring
    _ ≤ |a * (b - d)| + |d * (a - c)| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha.1, abs_of_nonneg hd.1]
      exact add_le_add (mul_le_mul ha.2 hy (abs_nonneg _) (ha.1.trans ha.2))
        (mul_le_mul hd.2 hx (abs_nonneg _) (hd.1.trans hd.2))

omit [Fintype ι] in
/-- Products of bounded nonnegative factors preserve a sum of their absolute errors. -/
theorem abs_prod_sub_prod_le (D : Finset ι) {f g E : ι → ℝ} {B : ℝ} (hB : 1 ≤ B)
    (hf : ∀ d ∈ D, f d ∈ Set.Icc 0 B) (hg : ∀ d ∈ D, g d ∈ Set.Icc 0 B)
    (hE : ∀ d ∈ D, |f d - g d| ≤ E d) :
    |(∏ d ∈ D, f d) - ∏ d ∈ D, g d| ≤ B ^ D.card * ∑ d ∈ D, E d := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert a D ha ih =>
    have haD : a ∈ insert a D := Finset.mem_insert_self _ _
    have hD : ∀ d ∈ D, d ∈ insert a D := fun _ hd => Finset.mem_insert_of_mem hd
    have h0B : 0 ≤ B := zero_le_one.trans hB
    have hgD : (∏ d ∈ D, g d) ∈ Set.Icc 0 (B ^ D.card) :=
      ⟨Finset.prod_nonneg fun d hd => (hg d (hD d hd)).1,
        calc
          _ ≤ ∏ _d ∈ D, B := Finset.prod_le_prod₀
            (fun d hd => (hg d (hD d hd)).1) (fun d hd => (hg d (hD d hd)).2)
          _ = _ := by simp⟩
    have hEa : 0 ≤ E a := (abs_nonneg _).trans (hE a haD)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
      pow_succ, Finset.sum_insert ha]
    calc
      _ ≤ B * (B ^ D.card * ∑ d ∈ D, E d) + B ^ D.card * E a :=
        abs_mul_sub_mul_le (hf a haD) hgD (hE a haD)
          (ih (fun d hd => hf d (hD d hd)) (fun d hd => hg d (hD d hd))
            (fun d hd => hE d (hD d hd)))
      _ ≤ B * (B ^ D.card * ∑ d ∈ D, E d) + B * (B ^ D.card * E a) :=
        add_le_add le_rfl (by simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hB (mul_nonneg (pow_nonneg h0B D.card) hEa))
      _ = _ := by ring

/-- Pair drift splits into changes from exceptional draws, the covariance
on shared coordinates, and the two marginal drifts. -/
theorem abs_expect_pair_sub_le (p : ι → ℝ) (h₀ : ∀ z, 0 ≤ p z) (h₁ : ∀ z, p z ≤ 1)
    (S T : Finset ι) {a b f g X Y : (ι → Bool) → ℝ} {oldF oldG F G eF eG : ℝ}
    (hfa : ∀ bits, a bits ∈ Set.Icc 0 F) (hgr : ∀ bits, g bits ∈ Set.Icc 0 G)
    (hfr : ∀ bits, f bits ∈ Set.Icc 0 F) (hOldG : oldG ∈ Set.Icc 0 G)
    (hf : IsLocal S f) (hg : IsLocal T g)
    (hX : ∀ bits, |a bits - f bits| ≤ F * X bits)
    (hY : ∀ bits, |b bits - g bits| ≤ G * Y bits)
    (hF : |expect p f - oldF| ≤ eF) (hG : |expect p g - oldG| ≤ eG) :
    |expect p (fun bits => a bits * b bits) - oldF * oldG| ≤
      F * G * (expect p X + expect p Y + 2 * ∑ z ∈ S ∩ T, p z) + F * eG + G * eF := by
  have hExc : |expect p (fun bits => a bits * b bits) - expect p (fun bits => f bits * g bits)| ≤
      F * G * (expect p X + expect p Y) := by
    have hterm (bits : ι → Bool) : |a bits * b bits - f bits * g bits| ≤
        F * G * (X bits + Y bits) := by
      refine (abs_mul_sub_mul_le (hfa bits) (hgr bits) (hX bits) (hY bits)).trans_eq ?_
      ring
    have hb := abs_expect_sub_le p h₀ h₁ hterm
    rw [expect_const_mul, show expect p (fun bits => X bits + Y bits) = expect p X + expect p Y
      from by simp [expect, mul_add, Finset.sum_add_distrib]] at hb
    exact hb
  have hMarg : |expect p f * expect p g - oldF * oldG| ≤ F * eG + G * eF := by
    have hrange : expect p f ∈ Set.Icc 0 F := by
      constructor
      · rw [← expect_const p 0]
        exact expect_mono p h₀ h₁ fun bits => (hfr bits).1
      · rw [← expect_const p F]
        exact expect_mono p h₀ h₁ fun bits => (hfr bits).2
    exact abs_mul_sub_mul_le hrange hOldG hF hG
  calc
    _ ≤ |expect p (fun bits => a bits * b bits) - expect p (fun bits => f bits * g bits)| +
        |expect p (fun bits => f bits * g bits) - oldF * oldG| := abs_sub_le _ _ _
    _ ≤ F * G * (expect p X + expect p Y) +
        (|expect p (fun bits => f bits * g bits) - expect p f * expect p g| +
          |expect p f * expect p g - oldF * oldG|) := add_le_add hExc (abs_sub_le _ _ _)
    _ ≤ F * G * (expect p X + expect p Y) +
        (2 * F * G * (∑ z ∈ S ∩ T, p z) + (F * eG + G * eF)) :=
      add_le_add le_rfl (add_le_add (abs_expect_mul_sub_le_overlap p h₀ h₁ S T hf hg hfr hgr) hMarg)
    _ = _ := by ring

end NibbleRoundDriftProbability

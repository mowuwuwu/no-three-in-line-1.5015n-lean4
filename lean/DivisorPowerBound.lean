import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Classical subpolynomial divisor bound: for every `ε > 0`, there is a constant
`C > 0` such that `m.divisors.card ≤ C * m ^ ε` for all `m ≥ 1`, and hence
`((Finset.Icc 1 N).sup (fun m => m.divisors.card) : ℝ) ≤ C * N ^ ε` for `N ≥ 1`. -/

open scoped BigOperators

namespace DivisorPowerBound

private theorem nat_add_one_le_two_pow (e : ℕ) : (e : ℝ) + 1 ≤ (2 : ℝ) ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ e := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    rw [Nat.cast_add, Nat.cast_one, pow_succ]
    linarith

private theorem prime_pow_divisors_card_le (p e : ℕ) (hp : Nat.Prime p) :
    (p ^ e).divisors.card ≤ e + 1 := by
  have hsub : (p ^ e).divisors ⊆ (Finset.range (e + 1)).image (p ^ ·) := by
    intro d hd
    rcases (Nat.dvd_prime_pow hp).mp (Nat.dvd_of_mem_divisors hd) with ⟨k, hk, rfl⟩
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (Finset.card_range _))

private theorem mul_divisors_card_le (a b : ℕ) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb; simp
  have hsub : (a * b).divisors ⊆ (a.divisors ×ˢ b.divisors).image (fun x => x.1 * x.2) := by
    intro d hd
    have hdvd : d ∣ a * b := Nat.dvd_of_mem_divisors hd
    let u := Nat.gcd d a
    have hu_pos : 0 < u := Nat.gcd_pos_of_pos_right d (Nat.pos_of_ne_zero ha)
    have hua : u ∣ a := Nat.gcd_dvd_right d a
    have hud : u ∣ d := Nat.gcd_dvd_left d a
    have hcop : Nat.Coprime (d / u) (a / u) := Nat.coprime_div_gcd_div_gcd hu_pos
    have hmul_dvd : u * (d / u) ∣ u * ((a / u) * b) := by
      rw [Nat.mul_div_cancel' hud, ← mul_assoc, Nat.mul_div_cancel' hua]
      exact hdvd
    have hdv : d / u ∣ b :=
      hcop.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left hu_pos).mp hmul_dvd)
    exact Finset.mem_image.mpr ⟨(u, d / u),
      Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hua, ha⟩, Nat.mem_divisors.mpr ⟨hdv, hb⟩⟩,
      Nat.mul_div_cancel' hud⟩
  exact (Finset.card_le_card hsub).trans
    (Finset.card_image_le.trans_eq (Finset.card_product _ _))

private theorem prime_pow_factor_bound {ε : ℝ} (hε : 0 < ε) (p e : ℕ) (hp : Nat.Prime p) :
    ((p ^ e).divisors.card : ℝ) ≤
      (if (p : ℝ) < (2 : ℝ) ^ ε⁻¹ then (Real.log 2 * ε)⁻¹ + 1 else 1) *
        ((p ^ e : ℕ) : ℝ) ^ ε := by
  have hcard : ((p ^ e).divisors.card : ℝ) ≤ (e : ℝ) + 1 := by
    exact_mod_cast prime_pow_divisors_card_le p e hp
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hrpow_pe : ((p ^ e : ℕ) : ℝ) ^ ε = (p : ℝ) ^ (ε * (e : ℝ)) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) e, ← Real.rpow_mul hp_pos.le]
    ring_nf
  split_ifs with hlt
  · have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hc : 0 < Real.log 2 * ε := mul_pos hlog2 hε
    have hexp := Real.add_one_le_exp ((Real.log 2 * ε) * (e : ℝ))
    have hrpow2 : Real.exp ((Real.log 2 * ε) * (e : ℝ)) = (2 : ℝ) ^ (ε * (e : ℝ)) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring_nf
    have he_le : (e : ℝ) ≤ (Real.log 2 * ε)⁻¹ * (2 : ℝ) ^ (ε * (e : ℝ)) := by
      have h1 : (Real.log 2 * ε) * (e : ℝ) ≤ (2 : ℝ) ^ (ε * (e : ℝ)) := by linarith [hexp, hrpow2]
      calc
        (e : ℝ) = (Real.log 2 * ε)⁻¹ * ((Real.log 2 * ε) * (e : ℝ)) := by
          field_simp [hc.ne']
        _ ≤ (Real.log 2 * ε)⁻¹ * (2 : ℝ) ^ (ε * (e : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc.le)
    have h2_le_p : (2 : ℝ) ^ (ε * (e : ℝ)) ≤ ((p ^ e : ℕ) : ℝ) ^ ε := by
      rw [hrpow_pe]
      exact Real.rpow_le_rpow (by norm_num) hp2 (mul_nonneg hε.le (Nat.cast_nonneg e))
    have h1_le_2 : (1 : ℝ) ≤ (2 : ℝ) ^ (ε * (e : ℝ)) :=
      Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (mul_nonneg hε.le (Nat.cast_nonneg e))
    calc
      ((p ^ e).divisors.card : ℝ) ≤ (e : ℝ) + 1 := hcard
      _ ≤ (Real.log 2 * ε)⁻¹ * (2 : ℝ) ^ (ε * (e : ℝ)) + (2 : ℝ) ^ (ε * (e : ℝ)) :=
          add_le_add he_le h1_le_2
      _ = ((Real.log 2 * ε)⁻¹ + 1) * (2 : ℝ) ^ (ε * (e : ℝ)) := by ring
      _ ≤ ((Real.log 2 * ε)⁻¹ + 1) * ((p ^ e : ℕ) : ℝ) ^ ε :=
          mul_le_mul_of_nonneg_left h2_le_p (by positivity)
  · have hge : (2 : ℝ) ^ ε⁻¹ ≤ (p : ℝ) := not_lt.mp hlt
    have h2_le_peps : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
      calc
        (2 : ℝ) = ((2 : ℝ) ^ ε⁻¹) ^ ε := (Real.rpow_inv_rpow (by norm_num) hε.ne').symm
        _ ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by positivity) hge hε.le
    have hpow : (2 : ℝ) ^ e ≤ ((p : ℝ) ^ ε) ^ e :=
      pow_le_pow_left₀ (by norm_num) h2_le_peps e
    have hrpow_pe2 : ((p : ℝ) ^ ε) ^ e = ((p ^ e : ℕ) : ℝ) ^ ε := by
      rw [← Real.rpow_natCast ((p : ℝ) ^ ε) e, ← Real.rpow_mul hp_pos.le, hrpow_pe]
    rw [one_mul]
    exact hcard.trans ((nat_add_one_le_two_pow e).trans (hpow.trans_eq hrpow_pe2))

/-- Explicit subpolynomial divisor bound for every `m ≥ 1`. -/
theorem divisor_card_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ m : ℕ, 1 ≤ m → (m.divisors.card : ℝ) ≤ C * (m : ℝ) ^ ε := by
  let M : ℕ := ⌈(2 : ℝ) ^ ε⁻¹⌉₊
  let C_small : ℝ := (Real.log 2 * ε)⁻¹ + 1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hCs_ge1 : 1 ≤ C_small := by
    have : 0 ≤ (Real.log 2 * ε)⁻¹ := inv_nonneg.mpr (mul_pos hlog2 hε).le
    dsimp [C_small]
    linarith
  let S (m : ℕ) : Finset ℕ := (Finset.range M).filter (· ∣ m)
  have hclaim : ∀ m : ℕ, 1 ≤ m →
      (m.divisors.card : ℝ) ≤ C_small ^ (S m).card * (m : ℝ) ^ ε := by
    intro m hm
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases eq_or_lt_of_le hm with rfl | hm2
      · simp only [Nat.divisors_one, Finset.card_singleton, Nat.cast_one, Real.one_rpow, mul_one]
        exact one_le_pow₀ hCs_ge1
      · let p := m.minFac
        have hp : Nat.Prime p := Nat.minFac_prime (by omega)
        have hp_dvd : p ∣ m := Nat.minFac_dvd m
        let e := m.factorization p
        have he_pos : 0 < e := hp.factorization_pos_of_dvd (by omega) hp_dvd
        have hpe_dvd : p ^ e ∣ m := Nat.ordProj_dvd m p
        let q := m / p ^ e
        have hmul : p ^ e * q = m := Nat.mul_div_cancel' hpe_dvd
        have hpe_ge2 : 2 ≤ p ^ e := by
          have : 2 ≤ p := hp.two_le
          exact this.trans (Nat.le_self_pow he_pos.ne' p)
        have hq_pos : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd (by omega) hpe_dvd) (by omega)
        have hq_lt : q < m := by
          calc
            q < 2 * q := by omega
            _ ≤ p ^ e * q := Nat.mul_le_mul_right q hpe_ge2
            _ = m := hmul
        have hnot_dvd : ¬ p ∣ q := Nat.not_dvd_ordCompl hp (by omega)
        have ihq := ih q hq_lt hq_pos
        have hf := prime_pow_factor_bound hε p e hp
        have hSsub : S q ⊆ S m := by
          intro x hx
          rcases Finset.mem_filter.mp hx with ⟨hxM, hxq⟩
          exact Finset.mem_filter.mpr ⟨hxM, hxq.trans (hmul ▸ dvd_mul_left q (p ^ e))⟩
        have hcard_m : (m.divisors.card : ℝ) ≤
            ((p ^ e).divisors.card : ℝ) * (q.divisors.card : ℝ) := by
          rw [← hmul]
          exact_mod_cast mul_divisors_card_le (p ^ e) q
        have hsplit_C :
            (if (p : ℝ) < (2 : ℝ) ^ ε⁻¹ then C_small else 1) * C_small ^ (S q).card ≤
              C_small ^ (S m).card := by
          by_cases hlt : (p : ℝ) < (2 : ℝ) ^ ε⁻¹
          · rw [ite_eq_left hlt]
            have hpM : p < M := Nat.lt_ceil.mpr hlt
            have hpSm : p ∈ S m := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpM, hp_dvd⟩
            have hpSq : p ∉ S q := fun h => hnot_dvd (Finset.mem_filter.mp h).2
            have hss : S q ⊂ S m := Finset.ssubset_iff_subset_ne.mpr
              ⟨hSsub, fun h => hpSq (h ▸ hpSm)⟩
            have hScard : (S q).card + 1 ≤ (S m).card := Finset.card_lt_card hss
            rw [mul_comm, ← pow_succ]
            exact pow_le_pow_right₀ hCs_ge1 hScard
          · rw [ite_eq_right hlt, one_mul]
            exact pow_le_pow_right₀ hCs_ge1 (Finset.card_le_card hSsub)
        have hmul_pow : ((p ^ e : ℕ) : ℝ) ^ ε * (q : ℝ) ^ ε = (m : ℝ) ^ ε := by
          rw [← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← Nat.cast_mul, hmul]
        calc
          (m.divisors.card : ℝ) ≤ ((p ^ e).divisors.card : ℝ) * (q.divisors.card : ℝ) := hcard_m
          _ ≤ ((if (p : ℝ) < (2 : ℝ) ^ ε⁻¹ then C_small else 1) * ((p ^ e : ℕ) : ℝ) ^ ε) *
                (C_small ^ (S q).card * (q : ℝ) ^ ε) :=
              mul_le_mul hf ihq (Nat.cast_nonneg _) (by positivity)
          _ = ((if (p : ℝ) < (2 : ℝ) ^ ε⁻¹ then C_small else 1) * C_small ^ (S q).card) *
                (((p ^ e : ℕ) : ℝ) ^ ε * (q : ℝ) ^ ε) := by ring
          _ ≤ C_small ^ (S m).card * (m : ℝ) ^ ε := by
              rw [hmul_pow]
              exact mul_le_mul_of_nonneg_right hsplit_C (Real.rpow_nonneg (Nat.cast_nonneg m) _)
  refine ⟨C_small ^ M, pow_pos (by linarith) M, fun m hm => ?_⟩
  refine (hclaim m hm).trans ?_
  have hScard : (S m).card ≤ M := by
    calc
      (S m).card ≤ (Finset.range M).card := Finset.card_filter_le _ _
      _ = M := Finset.card_range M
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hCs_ge1 hScard)
    (Real.rpow_nonneg (Nat.cast_nonneg m) _)

/-- Uniform upper-envelope bound on `sup_{1 ≤ m ≤ N} d(m)`. -/
theorem tauSup_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N →
      (((Finset.Icc 1 N).sup fun m => m.divisors.card : ℕ) : ℝ) ≤ C * (N : ℝ) ^ ε := by
  obtain ⟨C, hC, hdiv⟩ := divisor_card_le_rpow hε
  refine ⟨C, hC, fun N hN => ?_⟩
  have hne : (Finset.Icc 1 N).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩
  obtain ⟨m, hmI, hmsup⟩ := Finset.exists_mem_eq_sup (Finset.Icc 1 N) hne (fun m => m.divisors.card)
  rw [hmsup]
  obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hmI
  refine (hdiv m hm1).trans ?_
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg m) (by exact_mod_cast hmN) hε.le) hC.le

end DivisorPowerBound

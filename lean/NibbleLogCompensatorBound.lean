import NibblePhiBounds
import DiscreteRadonBridge
import NibbleClockWeights

/-! Proposition 4.4 Step 3 (`-log Z_{q^*}(v) ≤ (α(v/n) + η/10) log n` upper bound):
1. Elementary 4-line bound `-log(1 - p) ≤ (1 + 2 pMax) p` for `0 ≤ p ≤ pMax ≤ 1/2`.
2. Triangle-product algebra `∑_{i < j} c_i c_j ≤ (1/2) (∑_i c_i)^2`.
3. Short-range (`1 ≤ a ≤ A0`) and long-range (`a > a_*`) `-log` assembly. -/

open GridLineSupports RawNibbleProcess NibbleClockWeights NibblePhiBounds
open scoped BigOperators Classical

namespace NibbleLogCompensatorBound

/-- For `0 ≤ p ≤ pMax ≤ 1/2`, `-Real.log (1 - p) ≤ (1 + 2 * pMax) * p`. -/
theorem neg_log_one_sub_le {p pMax : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ pMax) (hpMax : pMax ≤ 1 / 2) :
    -Real.log (1 - p) ≤ (1 + 2 * pMax) * p := by
  have h1mp : 0 < 1 - p := by linarith
  have hinv_eq : -Real.log (1 - p) = Real.log ((1 - p)⁻¹) := by
    rw [Real.log_inv]
  have hlog_le : Real.log ((1 - p)⁻¹) ≤ (1 - p)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr h1mp)
  have hsub_eq : (1 - p)⁻¹ - 1 = p / (1 - p) := by
    field_simp [h1mp.ne']
    ring
  have hden : 1 / (1 - p) ≤ 1 + 2 * pMax := by
    rw [div_le_iff₀ h1mp]
    nlinarith
  calc
    -Real.log (1 - p) = Real.log ((1 - p)⁻¹) := hinv_eq
    _ ≤ (1 - p)⁻¹ - 1 := hlog_le
    _ = p * (1 / (1 - p)) := by rw [hsub_eq]; ring
    _ ≤ p * (1 + 2 * pMax) := mul_le_mul_of_nonneg_left hden hp0
    _ = (1 + 2 * pMax) * p := by ring

/-- Dropping the diagonal and using symmetry gives `∑_{i < j} c i * c j ≤ (1/2) * (∑ c)^2`. -/
theorem sum_lt_mul_le_half_sq (q : ℕ) (c : ℕ → ℝ) :
    (∑ i ∈ Finset.range q, ∑ j ∈ Finset.range q, if i < j then c i * c j else 0) ≤
      (1 / 2 : ℝ) * (∑ i ∈ Finset.range q, c i) ^ 2 := by
  have hsymm :
      (∑ i ∈ Finset.range q, ∑ j ∈ Finset.range q, if i < j then c i * c j else 0) =
        ∑ i ∈ Finset.range q, ∑ j ∈ Finset.range q, if j < i then c i * c j else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp [mul_comm]
  have hsplit :
      (∑ i ∈ Finset.range q, c i) ^ 2 =
        (∑ i ∈ Finset.range q, ∑ j ∈ Finset.range q, if i < j then c i * c j else 0) +
        (∑ i ∈ Finset.range q, ∑ j ∈ Finset.range q, if j < i then c i * c j else 0) +
        (∑ i ∈ Finset.range q, c i * c i) := by
    rw [pow_two, Finset.sum_mul_sum]
    have hdiag : (∑ i ∈ Finset.range q, c i * c i) =
        ∑ i ∈ Finset.range q, ∑ j ∈ Finset.range q, if i = j then c i * c j else 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      simp [hi]
    rw [hdiag, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.not_gt, h.ne]
    · simp
    · simp [h, h.not_gt, h.ne']
  have hdiag_nn : 0 ≤ ∑ i ∈ Finset.range q, c i * c i :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg (c i)
  linarith

/-- One-round `-log` bound for a finite product `∏ w ∈ S, (1 - p w)` when `0 ≤ p w ≤ pMax ≤ 1/2`. -/
theorem neg_log_prod_one_sub_le {α : Type*} (S : Finset α) (p : α → ℝ) (pMax : ℝ)
    (hp0 : ∀ w ∈ S, 0 ≤ p w) (hp : ∀ w ∈ S, p w ≤ pMax) (hpMax : pMax ≤ 1 / 2) :
    -Real.log (∏ w ∈ S, (1 - p w)) ≤ (1 + 2 * pMax) * ∑ w ∈ S, p w := by
  have hpos : ∀ w ∈ S, 0 < 1 - p w := fun w hw => by linarith [hp w hw]
  have hprod_pos : ∀ w ∈ S, (1 - p w) ≠ 0 := fun w hw => (hpos w hw).ne'
  rw [Real.log_prod hprod_pos]
  have hneg : -(∑ w ∈ S, Real.log (1 - p w)) = ∑ w ∈ S, -Real.log (1 - p w) := by
    simp [Finset.sum_neg_distrib]
  rw [hneg, Finset.mul_sum]
  refine Finset.sum_le_sum fun w hw => neg_log_one_sub_le (hp0 w hw) (hp w hw) hpMax

/-- Short-line `-log` contribution is `O_{A0, η}(1)` from `shortDirections_card_le` and a positive gap lower bound. -/
theorem short_directions_neg_log_le (A0 : ℕ) (ψ : Point → ℝ) {c : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1) (hψ : ∀ d ∈ shortDirections A0, c ≤ ψ d) :
    (∑ d ∈ shortDirections A0, -Real.log (ψ d)) ≤
      ((2 * (A0 : ℝ) + 1) ^ 2) * Real.log (c⁻¹) := by
  have hcard : ((shortDirections A0).card : ℝ) ≤ (2 * (A0 : ℝ) + 1) ^ 2 := by
    exact_mod_cast NibblePhiBounds.shortDirections_card_le A0
  have hlog : ∀ d ∈ shortDirections A0, -Real.log (ψ d) ≤ Real.log (c⁻¹) := by
    intro d hd
    have hpos : 0 < ψ d := lt_of_lt_of_le hc0 (hψ d hd)
    rw [← Real.log_inv]
    exact Real.log_le_log (inv_pos.mpr hpos) (inv_anti₀ hc0 (hψ d hd))
  have hln : 0 ≤ Real.log (c⁻¹) := Real.log_nonneg ((one_le_inv₀ hc0).mpr hc1)
  calc
    (∑ d ∈ shortDirections A0, -Real.log (ψ d))
        ≤ ∑ _d ∈ shortDirections A0, Real.log (c⁻¹) := Finset.sum_le_sum hlog
    _ = ((shortDirections A0).card : ℝ) * Real.log (c⁻¹) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 * (A0 : ℝ) + 1) ^ 2) * Real.log (c⁻¹) :=
        mul_le_mul_of_nonneg_right hcard hln

/-- Proposition 4.4 Step 3 (long-line `-log` reduction):
Accumulating one-round `-log (∏ (1 - p))` over `j < q` reduces `-log Z^{(> a_*)}(v)`
to `(1 + 2 pMax) * ((1/2) * ∑_L (μ_L^{disc}(q))^2 + err * ∑_{j < q} Δρ j)`. -/
theorem long_lines_neg_log_le {J : Type*} (lines : Finset J) (q : ℕ)
    (Δρ : ℕ → ℝ) (Δμ : ℕ → J → ℝ) (Zprod : ℕ → ℝ) (pMax err : ℝ)
    (hpMax0 : 0 ≤ pMax) (_hpMax : pMax ≤ 1 / 2)
    (_hΔρ : ∀ j < q, 0 ≤ Δρ j) (_hΔμ : ∀ j < q, ∀ L ∈ lines, 0 ≤ Δμ j L)
    (_herr : 0 ≤ err)
    (hZ : ∀ j < q, -Real.log (Zprod j) ≤
      (1 + 2 * pMax) * ((∑ L ∈ lines, Δμ j L *
        ∑ i ∈ Finset.range j, Δμ i L) + Δρ j * err)) :
    (∑ j ∈ Finset.range q, -Real.log (Zprod j)) ≤
      (1 + 2 * pMax) *
        ((1 / 2 : ℝ) * (∑ L ∈ lines, (∑ j ∈ Finset.range q, Δμ j L) ^ 2) +
          (∑ j ∈ Finset.range q, Δρ j) * err) := by
  have hp_nn : 0 ≤ 1 + 2 * pMax := by linarith
  have h1 :
      (∑ j ∈ Finset.range q, -Real.log (Zprod j)) ≤
        (1 + 2 * pMax) *
          ((∑ j ∈ Finset.range q, ∑ L ∈ lines, Δμ j L * ∑ i ∈ Finset.range j, Δμ i L) +
            (∑ j ∈ Finset.range q, Δρ j) * err) := by
    calc
      (∑ j ∈ Finset.range q, -Real.log (Zprod j))
          ≤ ∑ j ∈ Finset.range q, (1 + 2 * pMax) *
              ((∑ L ∈ lines, Δμ j L * ∑ i ∈ Finset.range j, Δμ i L) + Δρ j * err) :=
            Finset.sum_le_sum fun j hj => hZ j (Finset.mem_range.mp hj)
      _ = (1 + 2 * pMax) * ∑ j ∈ Finset.range q,
            ((∑ L ∈ lines, Δμ j L * ∑ i ∈ Finset.range j, Δμ i L) + Δρ j * err) := by
            rw [← Finset.mul_sum]
      _ = (1 + 2 * pMax) *
            ((∑ j ∈ Finset.range q, ∑ L ∈ lines, Δμ j L * ∑ i ∈ Finset.range j, Δμ i L) +
              (∑ j ∈ Finset.range q, Δρ j) * err) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  refine h1.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hp_nn)
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun L hL => ?_
  have hpair_eq :
      (∑ j ∈ Finset.range q, Δμ j L * ∑ i ∈ Finset.range j, Δμ i L) =
        ∑ i ∈ Finset.range q, ∑ j ∈ Finset.range q, if i < j then Δμ i L * Δμ j L else 0 := by
    calc
      (∑ j ∈ Finset.range q, Δμ j L * ∑ i ∈ Finset.range j, Δμ i L)
          = ∑ j ∈ Finset.range q, ∑ i ∈ Finset.range j, Δμ j L * Δμ i L := by
            refine Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
      _ = ∑ j ∈ Finset.range q, ∑ i ∈ Finset.range q,
            if i < j then Δμ i L * Δμ j L else 0 := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hjq := Finset.mem_range.mp hj
            rw [← Finset.sum_filter]
            have hfilt : (Finset.range q).filter (· < j) = Finset.range j := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_range]
              exact ⟨And.right, fun hij => ⟨lt_trans hij hjq, hij⟩⟩
            rw [hfilt]
            refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      _ = _ := Finset.sum_comm
  rw [hpair_eq]
  exact sum_lt_mul_le_half_sq q (fun i => Δμ i L)

end NibbleLogCompensatorBound
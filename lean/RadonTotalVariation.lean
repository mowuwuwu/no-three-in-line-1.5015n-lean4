import CoprimeSlopeEquidistribution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Corollary 2.2a: Total variation bounds on [-1, 1] for chord length functions
and piecewise-constant weighted squares over sub-rectangles. -/

open CoprimeSlopeEquidistribution Set
open scoped BigOperators

namespace RadonTotalVariation

/-- Bounded total variation on an arbitrary closed interval [a, b]. -/
def HasTVBoundOn (F : ℝ → ℝ) (a b V : ℝ) : Prop :=
  ∀ (n : ℕ) (s : ℕ → ℝ), Monotone s → s 0 = a → s n = b →
    (∑ i ∈ Finset.range n, |F (s (i + 1)) - F (s i)|) ≤ V

theorem hasTVBound_iff_hasTVBoundOn (F : ℝ → ℝ) (V : ℝ) :
    HasTVBound F V ↔ HasTVBoundOn F (-1) 1 V :=
  Iff.rfl

theorem hasTVBoundOn_mono {F : ℝ → ℝ} {a b V W : ℝ}
    (hV : HasTVBoundOn F a b V) (hVW : V ≤ W) : HasTVBoundOn F a b W :=
  fun n s hs h0 hn => (hV n s hs h0 hn).trans hVW

theorem hasTVBoundOn_nonneg {F : ℝ → ℝ} {a b V : ℝ} (hab : a ≤ b)
    (hV : HasTVBoundOn F a b V) : 0 ≤ V := by
  let s : ℕ → ℝ := fun i => if i = 0 then a else b
  have hs : Monotone s := by
    intro i j hij
    dsimp [s]
    split_ifs with h1 h2
    · exact le_rfl
    · exact hab
    · exfalso; omega
    · exact le_rfl
  have hbound := hV 1 s hs (by simp [s]) (by simp [s])
  simp only [Finset.range_one, Finset.sum_singleton] at hbound
  exact (abs_nonneg _).trans hbound

theorem hasTVBoundOn_const (c a b : ℝ) : HasTVBoundOn (fun _ => c) a b 0 := by
  intro n s _ _ _
  simp

private theorem sum_abs_monotoneOn {F : ℝ → ℝ} {s : ℕ → ℝ} {m n : ℕ}
    (hmn : m ≤ n) (_hs : Monotone s)
    (hF : ∀ i, m ≤ i → i < n → F (s i) ≤ F (s (i + 1))) :
    ∑ i ∈ Finset.Ico m n, |F (s (i + 1)) - F (s i)| = F (s n) - F (s m) := by
  have hcongr :
      ∑ i ∈ Finset.Ico m n, |F (s (i + 1)) - F (s i)| =
        ∑ i ∈ Finset.Ico m n, (F (s (i + 1)) - F (s i)) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_Ico] at hi
    exact abs_of_nonneg (sub_nonneg.mpr (hF i hi.1 hi.2))
  rw [hcongr, Finset.sum_Ico_eq_sub _ hmn]
  simp [Finset.sum_range_sub (fun i => F (s i))]

private theorem sum_abs_antitoneOn {F : ℝ → ℝ} {s : ℕ → ℝ} {m n : ℕ}
    (hmn : m ≤ n) (_hs : Monotone s)
    (hF : ∀ i, m ≤ i → i < n → F (s (i + 1)) ≤ F (s i)) :
    ∑ i ∈ Finset.Ico m n, |F (s (i + 1)) - F (s i)| = F (s m) - F (s n) := by
  have hcongr :
      ∑ i ∈ Finset.Ico m n, |F (s (i + 1)) - F (s i)| =
        ∑ i ∈ Finset.Ico m n, (F (s i) - F (s (i + 1))) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_Ico] at hi
    rw [← abs_neg, neg_sub]
    exact abs_of_nonneg (sub_nonneg.mpr (hF i hi.1 hi.2))
  rw [hcongr, Finset.sum_Ico_eq_sub _ hmn]
  have hn := Finset.sum_range_sub (fun i => -F (s i)) n
  have hm := Finset.sum_range_sub (fun i => -F (s i)) m
  simp only [neg_sub_neg] at hn hm
  have heq : (∑ i ∈ Finset.range n, (F (s i) - F (s (i + 1)))) = F (s 0) - F (s n) := by
    simpa [sub_eq_add_neg, add_comm] using hn
  have heq2 : (∑ i ∈ Finset.range m, (F (s i) - F (s (i + 1)))) = F (s 0) - F (s m) := by
    simpa [sub_eq_add_neg, add_comm] using hm
  rw [heq, heq2]
  ring

theorem hasTVBoundOn_monotoneOn {F : ℝ → ℝ} {a b : ℝ}
    (hm : MonotoneOn F (Icc a b)) : HasTVBoundOn F a b (F b - F a) := by
  intro n s hs h0 hn
  have hle : ∑ i ∈ Finset.Ico 0 n, |F (s (i + 1)) - F (s i)| = F (s n) - F (s 0) := by
    refine sum_abs_monotoneOn (Nat.zero_le n) hs fun i _ hin => ?_
    refine hm ⟨by rw [← h0]; exact hs (Nat.zero_le i), by rw [← hn]; exact hs (by omega)⟩
      ⟨by rw [← h0]; exact hs (Nat.zero_le _), by rw [← hn]; exact hs (by omega)⟩ (hs (by omega))
  simpa [Nat.Ico_zero_eq_range, h0, hn] using hle.le

theorem hasTVBoundOn_antitoneOn {F : ℝ → ℝ} {a b : ℝ}
    (hm : AntitoneOn F (Icc a b)) : HasTVBoundOn F a b (F a - F b) := by
  intro n s hs h0 hn
  have hle : ∑ i ∈ Finset.Ico 0 n, |F (s (i + 1)) - F (s i)| = F (s 0) - F (s n) := by
    refine sum_abs_antitoneOn (Nat.zero_le n) hs fun i _ hin => ?_
    refine hm ⟨by rw [← h0]; exact hs (Nat.zero_le i), by rw [← hn]; exact hs (by omega)⟩
      ⟨by rw [← h0]; exact hs (Nat.zero_le _), by rw [← hn]; exact hs (by omega)⟩ (hs (by omega))
  simpa [Nat.Ico_zero_eq_range, h0, hn] using hle.le

theorem hasTVBoundOn_of_monotoneOn_Ioc {F : ℝ → ℝ} {a b L U : ℝ} (hab : a ≤ b)
    (hbounds : ∀ x ∈ Icc a b, L ≤ F x ∧ F x ≤ U)
    (hm : MonotoneOn F (Ioc a b)) : HasTVBoundOn F a b (2 * (U - L)) := by
  intro n s hs h0 hn
  classical
  have hUL : 0 ≤ U - L := by
    have ha := hbounds a (left_mem_Icc.mpr hab)
    linarith [ha.1, ha.2]
  by_cases hex : ∃ i ∈ Finset.range (n + 1), a < s i
  · have hex' : ((Finset.range (n + 1)).filter fun i => a < s i).Nonempty := by
      obtain ⟨i, hi, hai⟩ := hex
      exact ⟨i, Finset.mem_filter.mpr ⟨hi, hai⟩⟩
    let k : ℕ := ((Finset.range (n + 1)).filter fun i => a < s i).min' hex'
    have hk_mem := Finset.min'_mem _ hex'
    have hk_range : k < n + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1
    have hk_gt : a < s k := (Finset.mem_filter.mp hk_mem).2
    have hk_pos : 0 < k := by
      by_contra h
      have hk0 : k = 0 := by omega
      rw [hk0, h0] at hk_gt
      exact lt_irrefl a hk_gt
    have hk_prev : s (k - 1) = a := by
      refine le_antisymm ?_ (by rw [← h0]; exact hs (Nat.zero_le _))
      by_contra hlt
      push Not at hlt
      have hk1 : k - 1 < n + 1 := by omega
      have hle := Finset.min'_le ((Finset.range (n + 1)).filter fun i => a < s i) (k - 1)
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk1, hlt⟩)
      omega
    have hsplit :
        ∑ i ∈ Finset.range n, |F (s (i + 1)) - F (s i)| =
          (∑ i ∈ Finset.range (k - 1), |F (s (i + 1)) - F (s i)|) +
            |F (s k) - F (s (k - 1))| +
            ∑ i ∈ Finset.Ico k n, |F (s (i + 1)) - F (s i)| := by
      have h1 : Finset.range n = Finset.Ico 0 k ∪ Finset.Ico k n := by
        ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      rw [h1, Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 0 k n)]
      have h2 : Finset.Ico 0 k = Finset.range (k - 1) ∪ {k - 1} := by
        ext i; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_range, Finset.mem_singleton]; omega
      rw [h2, Finset.sum_union (by simp), Finset.sum_singleton, Nat.sub_add_cancel hk_pos]
    have hpref : (∑ i ∈ Finset.range (k - 1), |F (s (i + 1)) - F (s i)|) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi_lt : i + 1 ≤ k - 1 := by rw [Finset.mem_range] at hi; omega
      have hsi : s i = a := le_antisymm (by rw [← hk_prev]; exact hs (by omega))
        (by rw [← h0]; exact hs (Nat.zero_le _))
      have hsi1 : s (i + 1) = a := le_antisymm (by rw [← hk_prev]; exact hs hi_lt)
        (by rw [← h0]; exact hs (Nat.zero_le _))
      simp [hsi, hsi1]
    have hs_k_mem : s k ∈ Icc a b :=
      ⟨hk_gt.le, by rw [← hn]; exact hs (by omega)⟩
    have ha_mem : a ∈ Icc a b := left_mem_Icc.mpr hab
    have hjump : |F (s k) - F (s (k - 1))| ≤ U - L := by
      rw [hk_prev, abs_sub_le_iff]
      constructor <;> linarith [hbounds _ hs_k_mem, hbounds _ ha_mem]
    have htail : ∑ i ∈ Finset.Ico k n, |F (s (i + 1)) - F (s i)| = F (s n) - F (s k) := by
      refine sum_abs_monotoneOn (by omega) hs fun i hik hin => ?_
      have ha_lt_i : a < s i := hk_gt.trans_le (hs hik)
      have ha_lt_i1 : a < s (i + 1) := hk_gt.trans_le (hs (by omega))
      exact hm ⟨ha_lt_i, by rw [← hn]; exact hs (by omega)⟩
        ⟨ha_lt_i1, by rw [← hn]; exact hs (by omega)⟩ (hs (by omega))
    have htail_le : F (s n) - F (s k) ≤ U - L := by
      rw [hn]
      linarith [hbounds _ (right_mem_Icc.mpr hab), hbounds _ hs_k_mem]
    rw [hsplit, hpref, zero_add]
    linarith [hjump, htail, htail_le]
  · push Not at hex
    have h0_sum : ∑ i ∈ Finset.range n, |F (s (i + 1)) - F (s i)| = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_range] at hi
      have hsi : s i = a := le_antisymm (hex i (Finset.mem_range.mpr (by omega)))
        (by rw [← h0]; exact hs (Nat.zero_le _))
      have hsi1 : s (i + 1) = a := le_antisymm (hex (i + 1) (Finset.mem_range.mpr (by omega)))
        (by rw [← h0]; exact hs (Nat.zero_le _))
      simp [hsi, hsi1]
    rw [h0_sum]
    linarith [hUL]

theorem hasTVBoundOn_of_antitoneOn_Ioc {F : ℝ → ℝ} {a b L U : ℝ} (hab : a ≤ b)
    (hbounds : ∀ x ∈ Icc a b, L ≤ F x ∧ F x ≤ U)
    (hm : AntitoneOn F (Ioc a b)) : HasTVBoundOn F a b (2 * (U - L)) := by
  have hneg := hasTVBoundOn_of_monotoneOn_Ioc (F := fun x => -F x) (L := -U) (U := -L) hab
    (fun x hx => ⟨by linarith [(hbounds x hx).2], by linarith [(hbounds x hx).1]⟩)
    (fun x hx y hy hxy => neg_le_neg (hm hx hy hxy))
  intro n s hs h0 hn
  have h1 := hneg n s hs h0 hn
  have hcongr : (∑ i ∈ Finset.range n, |F (s (i + 1)) - F (s i)|) =
      ∑ i ∈ Finset.range n, |-F (s (i + 1)) - -F (s i)| := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← abs_neg, neg_sub]
    ring_nf
  rw [hcongr]
  linarith [h1]

theorem hasTVBoundOn_of_monotoneOn_Ico {F : ℝ → ℝ} {a b L U : ℝ} (hab : a ≤ b)
    (hbounds : ∀ x ∈ Icc a b, L ≤ F x ∧ F x ≤ U)
    (hm : MonotoneOn F (Ico a b)) : HasTVBoundOn F a b (2 * (U - L)) := by
  have hneg := hasTVBoundOn_of_antitoneOn_Ioc (F := fun x => F (-x)) (a := -b) (b := -a)
    (L := L) (U := U) (neg_le_neg hab)
    (fun x hx => hbounds (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩)
    (fun x hx y hy hxy => hm ⟨by linarith [hy.2], by linarith [hy.1]⟩
      ⟨by linarith [hx.2], by linarith [hx.1]⟩ (neg_le_neg hxy))
  intro n s hs h0 hn
  let t : ℕ → ℝ := fun i => -s (n - i)
  have ht_mono : Monotone t := by
    intro i j hij
    dsimp [t]
    exact neg_le_neg (hs (Nat.sub_le_sub_left hij n))
  have ht0 : t 0 = -b := by simp [t, hn]
  have htn : t n = -a := by simp [t, h0]
  have hsum := hneg n t ht_mono ht0 htn
  have hbij : (∑ i ∈ Finset.range n, |F (s (i + 1)) - F (s i)|) =
      ∑ i ∈ Finset.range n, |F (-t (i + 1)) - F (-t i)| := by
    rw [← Finset.sum_range_reflect (fun i => |F (s (i + 1)) - F (s i)|) n]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    simp only [t, neg_neg]
    rw [show n - 1 - i + 1 = n - i by omega, show n - (i + 1) = n - 1 - i by omega, abs_sub_comm]
  rw [hbij]
  exact hsum

theorem hasTVBoundOn_of_antitoneOn_Ico {F : ℝ → ℝ} {a b L U : ℝ} (hab : a ≤ b)
    (hbounds : ∀ x ∈ Icc a b, L ≤ F x ∧ F x ≤ U)
    (hm : AntitoneOn F (Ico a b)) : HasTVBoundOn F a b (2 * (U - L)) := by
  have hneg := hasTVBoundOn_of_monotoneOn_Ico (F := fun x => -F x) (L := -U) (U := -L) hab
    (fun x hx => ⟨by linarith [(hbounds x hx).2], by linarith [(hbounds x hx).1]⟩)
    (fun x hx y hy hxy => neg_le_neg (hm hx hy hxy))
  intro n s hs h0 hn
  have h1 := hneg n s hs h0 hn
  have hcongr : (∑ i ∈ Finset.range n, |F (s (i + 1)) - F (s i)|) =
      ∑ i ∈ Finset.range n, |-F (s (i + 1)) - -F (s i)| := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← abs_neg, neg_sub]
    ring_nf
  rw [hcongr]
  linarith [h1]

theorem hasTVBoundOn_split {F : ℝ → ℝ} {a c b V1 V2 : ℝ}
    (hac : a ≤ c) (hcb : c ≤ b)
    (h1 : HasTVBoundOn F a c V1) (h2 : HasTVBoundOn F c b V2) :
    HasTVBoundOn F a b (V1 + V2) := by
  intro n s hs h0 hn
  classical
  have h0_mem : 0 ∈ (Finset.range (n + 1)).filter fun i => s i ≤ c := by
    rw [Finset.mem_filter, Finset.mem_range, h0]
    exact ⟨Nat.zero_lt_succ n, hac⟩
  let m : ℕ := ((Finset.range (n + 1)).filter fun i => s i ≤ c).max' ⟨0, h0_mem⟩
  have hm_mem := Finset.max'_mem _ ⟨0, h0_mem⟩
  have hm_range : m < n + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1
  have hm_le : s m ≤ c := (Finset.mem_filter.mp hm_mem).2
  by_cases hmn : m = n
  · have hsn : s n = c := le_antisymm (by rw [← hmn]; exact hm_le) (by rw [hn]; exact hcb)
    exact (h1 n s hs h0 hsn).trans (le_add_of_nonneg_right (hasTVBoundOn_nonneg hcb h2))
  · have hm_lt : m < n := by omega
    have hmp1_gt : c < s (m + 1) := by
      by_contra hle
      push Not at hle
      have hmem1 : m + 1 ∈ (Finset.range (n + 1)).filter fun i => s i ≤ c :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩
      have := Finset.le_max' _ _ hmem1
      omega
    let u : ℕ → ℝ := fun i => if i ≤ m then s i else c
    have hu_mono : Monotone u := by
      intro i j hij
      dsimp [u]
      split_ifs with hi hj hj
      · exact hs hij
      · exact (hs hi).trans hm_le
      · exfalso; omega
      · exact le_rfl
    have hu0 : u 0 = a := by simp [u, h0]
    have hu_end : u (m + 1) = c := by simp [u]
    have hu_bound := h1 (m + 1) u hu_mono hu0 hu_end
    have hu_split :
        ∑ i ∈ Finset.range (m + 1), |F (u (i + 1)) - F (u i)| =
          (∑ i ∈ Finset.range m, |F (s (i + 1)) - F (s i)|) + |F c - F (s m)| := by
      rw [Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        simp [u, show i ≤ m by omega, show i + 1 ≤ m by omega]
      · simp [u]
    let v : ℕ → ℝ := fun i => if i = 0 then c else s (m + i)
    have hv_mono : Monotone v := by
      intro i j hij
      dsimp [v]
      split_ifs with hi hj hj
      · exact le_rfl
      · exact hmp1_gt.le.trans (hs (by omega))
      · exfalso; omega
      · exact hs (by omega)
    have hv0 : v 0 = c := by simp [v]
    have hv_end : v (n - m) = b := by
      dsimp [v]
      simp [Nat.sub_ne_zero_iff_lt.mpr hm_lt, Nat.add_sub_cancel' hm_lt.le, hn]
    have hv_bound := h2 (n - m) v hv_mono hv0 hv_end
    have hv_split :
        ∑ i ∈ Finset.range (n - m), |F (v (i + 1)) - F (v i)| =
          |F (s (m + 1)) - F c| +
            ∑ j ∈ Finset.Ico (m + 1) n, |F (s (j + 1)) - F (s j)| := by
      have hk : n - m = (n - (m + 1)) + 1 := by omega
      rw [hk, Finset.sum_range_succ']
      simp only [v, ↓reduceIte, Nat.add_one_ne_zero]
      rw [add_comm, Finset.sum_Ico_eq_sum_range]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show m + (j + 1 + 1) = m + 1 + j + 1 by omega, show m + (j + 1) = m + 1 + j by omega]
    have hmain_split :
        ∑ i ∈ Finset.range n, |F (s (i + 1)) - F (s i)| =
          (∑ i ∈ Finset.range m, |F (s (i + 1)) - F (s i)|) +
            |F (s (m + 1)) - F (s m)| +
            ∑ j ∈ Finset.Ico (m + 1) n, |F (s (j + 1)) - F (s j)| := by
      have hIco : Finset.range n = Finset.Ico 0 (m + 1) ∪ Finset.Ico (m + 1) n := by
        ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      rw [hIco, Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 0 (m + 1) n),
        Nat.Ico_zero_eq_range, Finset.sum_range_succ]
    have htri : |F (s (m + 1)) - F (s m)| ≤ |F c - F (s m)| + |F (s (m + 1)) - F c| := by
      rw [show F (s (m + 1)) - F (s m) = (F (s (m + 1)) - F c) + (F c - F (s m)) by ring]
      exact (abs_add_le _ _).trans_eq (add_comm _ _)
    linarith [hmain_split, hu_split, hv_split, hu_bound, hv_bound, htri]

theorem hasTVBoundOn_add {F G : ℝ → ℝ} {a b VF VG : ℝ}
    (hF : HasTVBoundOn F a b VF) (hG : HasTVBoundOn G a b VG) :
    HasTVBoundOn (fun x => F x + G x) a b (VF + VG) := by
  intro n s hs h0 hn
  calc
    (∑ i ∈ Finset.range n, |(F (s (i + 1)) + G (s (i + 1))) - (F (s i) + G (s i))|)
        ≤ ∑ i ∈ Finset.range n, (|F (s (i + 1)) - F (s i)| + |G (s (i + 1)) - G (s i)|) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [show (F (s (i + 1)) + G (s (i + 1))) - (F (s i) + G (s i)) =
          (F (s (i + 1)) - F (s i)) + (G (s (i + 1)) - G (s i)) by ring]
      exact abs_add_le _ _
    _ = (∑ i ∈ Finset.range n, |F (s (i + 1)) - F (s i)|) +
        (∑ i ∈ Finset.range n, |G (s (i + 1)) - G (s i)|) := Finset.sum_add_distrib
    _ ≤ VF + VG := add_le_add (hF n s hs h0 hn) (hG n s hs h0 hn)

theorem hasTVBoundOn_sub {F G : ℝ → ℝ} {a b VF VG : ℝ}
    (hF : HasTVBoundOn F a b VF) (hG : HasTVBoundOn G a b VG) :
    HasTVBoundOn (fun x => F x - G x) a b (VF + VG) := by
  intro n s hs h0 hn
  calc
    (∑ i ∈ Finset.range n, |(F (s (i + 1)) - G (s (i + 1))) - (F (s i) - G (s i))|)
        ≤ ∑ i ∈ Finset.range n, (|F (s (i + 1)) - F (s i)| + |G (s (i + 1)) - G (s i)|) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [show (F (s (i + 1)) - G (s (i + 1))) - (F (s i) - G (s i)) =
          (F (s (i + 1)) - F (s i)) - (G (s (i + 1)) - G (s i)) by ring]
      exact abs_sub _ _
    _ = (∑ i ∈ Finset.range n, |F (s (i + 1)) - F (s i)|) +
        (∑ i ∈ Finset.range n, |G (s (i + 1)) - G (s i)|) := Finset.sum_add_distrib
    _ ≤ VF + VG := add_le_add (hF n s hs h0 hn) (hG n s hs h0 hn)

theorem hasTVBoundOn_smul {F : ℝ → ℝ} {c a b V : ℝ}
    (hF : HasTVBoundOn F a b V) :
    HasTVBoundOn (fun x => c * F x) a b (|c| * V) := by
  intro n s hs h0 hn
  calc
    (∑ i ∈ Finset.range n, |c * F (s (i + 1)) - c * F (s i)|)
        = ∑ i ∈ Finset.range n, |c| * |F (s (i + 1)) - F (s i)| := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_sub, abs_mul]
    _ = |c| * ∑ i ∈ Finset.range n, |F (s (i + 1)) - F (s i)| := by rw [Finset.mul_sum]
    _ ≤ |c| * V := mul_le_mul_of_nonneg_left (hF n s hs h0 hn) (abs_nonneg c)

private theorem abs_max_sub_max_le (a b c d : ℝ) :
    |max a b - max c d| ≤ |a - c| + |b - d| := by
  have ha : |a - c| ≥ 0 := abs_nonneg _
  have hb : |b - d| ≥ 0 := abs_nonneg _
  rw [abs_le]
  have h1 : a - c ≤ |a - c| := le_abs_self _
  have h2 : c - a ≤ |a - c| := by rw [← abs_neg, neg_sub]; exact le_abs_self _
  have h3 : b - d ≤ |b - d| := le_abs_self _
  have h4 : d - b ≤ |b - d| := by rw [← abs_neg, neg_sub]; exact le_abs_self _
  constructor
  · have : max c d ≤ max a b + (|a - c| + |b - d|) :=
      max_le (by linarith [le_max_left a b]) (by linarith [le_max_right a b])
    linarith
  · have : max a b ≤ max c d + (|a - c| + |b - d|) :=
      max_le (by linarith [le_max_left c d]) (by linarith [le_max_right c d])
    linarith

theorem hasTVBoundOn_max {F G : ℝ → ℝ} {a b VF VG : ℝ}
    (hF : HasTVBoundOn F a b VF) (hG : HasTVBoundOn G a b VG) :
    HasTVBoundOn (fun x => max (F x) (G x)) a b (VF + VG) := by
  intro n s hs h0 hn
  calc
    (∑ i ∈ Finset.range n, |max (F (s (i + 1))) (G (s (i + 1))) - max (F (s i)) (G (s i))|)
        ≤ ∑ i ∈ Finset.range n, (|F (s (i + 1)) - F (s i)| + |G (s (i + 1)) - G (s i)|) :=
      Finset.sum_le_sum fun i _ => abs_max_sub_max_le _ _ _ _
    _ = (∑ i ∈ Finset.range n, |F (s (i + 1)) - F (s i)|) +
        (∑ i ∈ Finset.range n, |G (s (i + 1)) - G (s i)|) := Finset.sum_add_distrib
    _ ≤ VF + VG := add_le_add (hF n s hs h0 hn) (hG n s hs h0 hn)

theorem hasTVBoundOn_sq {F : ℝ → ℝ} {a b M V : ℝ}
    (hF : HasTVBoundOn F a b V) (hM : ∀ x ∈ Icc a b, |F x| ≤ M) :
    HasTVBoundOn (fun x => (F x) ^ 2) a b (2 * M * V) := by
  intro n s hs h0 hn
  by_cases hn0 : n = 0
  · subst hn0
    simp only [Finset.range_zero, Finset.sum_empty]
    have ha : a = b := by rw [← h0, ← hn]
    subst ha
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM a (left_mem_Icc.mpr le_rfl))
    exact mul_nonneg (by linarith) (hasTVBoundOn_nonneg le_rfl hF)
  · have hM0 : 0 ≤ M := by
      have ha : s 0 ∈ Icc a b := ⟨h0.ge, by rw [← hn]; exact hs (Nat.zero_le n)⟩
      exact (abs_nonneg _).trans (hM (s 0) ha)
    calc
      (∑ i ∈ Finset.range n, |(F (s (i + 1))) ^ 2 - (F (s i)) ^ 2|)
          ≤ ∑ i ∈ Finset.range n, (2 * M) * |F (s (i + 1)) - F (s i)| := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [Finset.mem_range] at hi
        rw [show (F (s (i + 1))) ^ 2 - (F (s i)) ^ 2 =
            (F (s (i + 1)) + F (s i)) * (F (s (i + 1)) - F (s i)) by ring, abs_mul]
        have hi_mem : s i ∈ Icc a b := ⟨by rw [← h0]; exact hs (Nat.zero_le _),
          by rw [← hn]; exact hs hi.le⟩
        have hi1_mem : s (i + 1) ∈ Icc a b := ⟨by rw [← h0]; exact hs (Nat.zero_le _),
          by rw [← hn]; exact hs (by omega)⟩
        have hsum : |F (s (i + 1)) + F (s i)| ≤ 2 * M :=
          (abs_add_le _ _).trans (by linarith [hM _ hi1_mem, hM _ hi_mem])
        exact mul_le_mul_of_nonneg_right hsum (abs_nonneg _)
      _ = (2 * M) * ∑ i ∈ Finset.range n, |F (s (i + 1)) - F (s i)| := by
        rw [← Finset.mul_sum]
      _ ≤ 2 * M * V := mul_le_mul_of_nonneg_left (hF n s hs h0 hn) (by linarith)

theorem hasTVBoundOn_sum {ι : Type*} (S : Finset ι) (w : ι → ℝ) (F : ι → ℝ → ℝ)
    (a b : ℝ) (V : ι → ℝ) (hF : ∀ j ∈ S, HasTVBoundOn (F j) a b (V j)) :
    HasTVBoundOn (fun x => ∑ j ∈ S, w j * F j x) a b (∑ j ∈ S, |w j| * V j) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa using hasTVBoundOn_const 0 a b
  | @insert j S hj ih =>
    have h1 := hasTVBoundOn_smul (c := w j) (hF j (Finset.mem_insert_self j S))
    have h2 := ih fun k hk => hF k (Finset.mem_insert_of_mem hk)
    have hadd := hasTVBoundOn_add h1 h2
    simpa [Finset.sum_insert hj] using hadd

/-- Clamp a real value to [lo, hi]. -/
def clamp (lo hi z : ℝ) : ℝ := max lo (min hi z)

theorem clamp_mem_Icc {lo hi z : ℝ} (h : lo ≤ hi) :
    lo ≤ clamp lo hi z ∧ clamp lo hi z ≤ hi :=
  ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

theorem clamp_mono {lo hi : ℝ} : Monotone (clamp lo hi) :=
  fun _ _ hab => max_le_max_left _ (min_le_min_left _ hab)

noncomputable def upperCut (x1 x2 y1 y2 x y s : ℝ) : ℝ :=
  if 0 < s then clamp (x1 - x) (x2 - x) ((y2 - y) / s)
  else if s < 0 then clamp (x1 - x) (x2 - x) ((y1 - y) / s)
  else if y ≤ y2 then x2 - x else x1 - x

noncomputable def lowerCut (x1 x2 y1 y2 x y s : ℝ) : ℝ :=
  if 0 < s then clamp (x1 - x) (x2 - x) ((y1 - y) / s)
  else if s < 0 then clamp (x1 - x) (x2 - x) ((y2 - y) / s)
  else if y1 ≤ y then x1 - x else x2 - x

noncomputable def chordLength (x1 x2 y1 y2 x y s : ℝ) : ℝ :=
  max 0 (upperCut x1 x2 y1 y2 x y s - lowerCut x1 x2 y1 y2 x y s)

private theorem upperCut_mem_Icc {x1 x2 y1 y2 x y s : ℝ} (hx : x1 ≤ x2) :
    x1 - x ≤ upperCut x1 x2 y1 y2 x y s ∧ upperCut x1 x2 y1 y2 x y s ≤ x2 - x := by
  have hle : x1 - x ≤ x2 - x := sub_le_sub_right hx x
  unfold upperCut
  split_ifs
  · exact clamp_mem_Icc hle
  · exact clamp_mem_Icc hle
  · exact ⟨hle, le_rfl⟩
  · exact ⟨le_rfl, hle⟩

private theorem lowerCut_mem_Icc {x1 x2 y1 y2 x y s : ℝ} (hx : x1 ≤ x2) :
    x1 - x ≤ lowerCut x1 x2 y1 y2 x y s ∧ lowerCut x1 x2 y1 y2 x y s ≤ x2 - x := by
  have hle : x1 - x ≤ x2 - x := sub_le_sub_right hx x
  unfold lowerCut
  split_ifs
  · exact clamp_mem_Icc hle
  · exact clamp_mem_Icc hle
  · exact ⟨le_rfl, hle⟩
  · exact ⟨hle, le_rfl⟩

theorem chordLength_bounds {x1 x2 y1 y2 x y s : ℝ} (hx : x1 ≤ x2) :
    0 ≤ chordLength x1 x2 y1 y2 x y s ∧ chordLength x1 x2 y1 y2 x y s ≤ x2 - x1 := by
  have hu := upperCut_mem_Icc (y1 := y1) (y2 := y2) (x := x) (y := y) (s := s) hx
  have hl := lowerCut_mem_Icc (y1 := y1) (y2 := y2) (x := x) (y := y) (s := s) hx
  unfold chordLength
  constructor
  · exact le_max_left _ _
  · exact max_le (sub_nonneg.mpr hx) (by linarith [hu.2, hl.1])

private theorem div_const_pos_antitoneOn {c : ℝ} (hc : 0 ≤ c) :
    AntitoneOn (fun s => c / s) (Ioc 0 1) := by
  intro s1 hs1 s2 hs2 h12
  exact div_le_div_of_nonneg_left hc hs1.1 h12

private theorem div_const_neg_monotoneOn {c : ℝ} (hc : c ≤ 0) :
    MonotoneOn (fun s => c / s) (Ioc 0 1) := by
  intro s1 hs1 s2 hs2 h12
  have h := div_const_pos_antitoneOn (c := -c) (neg_nonneg.mpr hc) hs1 hs2 h12
  simp only [neg_div] at h
  linarith

private theorem div_const_neg_interval_mono {c : ℝ} (hpos : 0 ≤ c) :
    AntitoneOn (fun s => c / s) (Ico (-1) 0) := by
  intro s1 hs1 s2 hs2 h12
  have hs1_neg : s1 < 0 := hs1.2
  have hs2_neg : s2 < 0 := hs2.2
  have h1 : 0 < -s2 := neg_pos.mpr hs2_neg
  have h2 : -s2 ≤ -s1 := neg_le_neg h12
  have hdiv := div_le_div_of_nonneg_left hpos h1 h2
  rw [div_neg, div_neg] at hdiv
  linarith

private theorem div_const_neg_interval_anti {c : ℝ} (hneg : c ≤ 0) :
    MonotoneOn (fun s => c / s) (Ico (-1) 0) := by
  intro s1 hs1 s2 hs2 h12
  have h := div_const_neg_interval_mono (c := -c) (neg_nonneg.mpr hneg) hs1 hs2 h12
  simp only [neg_div] at h
  linarith

private theorem upperCut_hasTVBoundOn {x1 x2 y1 y2 x y : ℝ} (hx : x1 ≤ x2) :
    HasTVBoundOn (upperCut x1 x2 y1 y2 x y) (-1) 1 (4 * (x2 - x1)) := by
  have h01 : HasTVBoundOn (upperCut x1 x2 y1 y2 x y) 0 1 (2 * (x2 - x1)) := by
    rw [show 2 * (x2 - x1) = 2 * ((x2 - x) - (x1 - x)) by ring]
    rcases le_total y y2 with hy | hy
    · refine hasTVBoundOn_of_antitoneOn_Ioc zero_le_one
        (fun s _ => upperCut_mem_Icc hx) ?_
      intro s1 hs1 s2 hs2 h12
      simp only [upperCut, hs1.1, hs2.1, ↓reduceIte]
      exact clamp_mono (div_const_pos_antitoneOn (sub_nonneg.mpr hy) hs1 hs2 h12)
    · refine hasTVBoundOn_of_monotoneOn_Ioc zero_le_one
        (fun s _ => upperCut_mem_Icc hx) ?_
      intro s1 hs1 s2 hs2 h12
      simp only [upperCut, hs1.1, hs2.1, ↓reduceIte]
      exact clamp_mono (div_const_neg_monotoneOn (sub_nonpos.mpr hy) hs1 hs2 h12)
  have h10 : HasTVBoundOn (upperCut x1 x2 y1 y2 x y) (-1) 0 (2 * (x2 - x1)) := by
    rw [show 2 * (x2 - x1) = 2 * ((x2 - x) - (x1 - x)) by ring]
    rcases le_total y y1 with hy | hy
    · refine hasTVBoundOn_of_antitoneOn_Ico (by norm_num)
        (fun s _ => upperCut_mem_Icc hx) ?_
      intro s1 hs1 s2 hs2 h12
      simp only [upperCut, not_lt.mpr hs1.2.le, not_lt.mpr hs2.2.le, hs1.2, hs2.2, ↓reduceIte]
      exact clamp_mono (div_const_neg_interval_mono (sub_nonneg.mpr hy) hs1 hs2 h12)
    · refine hasTVBoundOn_of_monotoneOn_Ico (by norm_num)
        (fun s _ => upperCut_mem_Icc hx) ?_
      intro s1 hs1 s2 hs2 h12
      simp only [upperCut, not_lt.mpr hs1.2.le, not_lt.mpr hs2.2.le, hs1.2, hs2.2, ↓reduceIte]
      exact clamp_mono (div_const_neg_interval_anti (sub_nonpos.mpr hy) hs1 hs2 h12)
  rw [show 4 * (x2 - x1) = 2 * (x2 - x1) + 2 * (x2 - x1) by ring]
  exact hasTVBoundOn_split (by norm_num) zero_le_one h10 h01

private theorem lowerCut_hasTVBoundOn {x1 x2 y1 y2 x y : ℝ} (hx : x1 ≤ x2) :
    HasTVBoundOn (lowerCut x1 x2 y1 y2 x y) (-1) 1 (4 * (x2 - x1)) := by
  have h01 : HasTVBoundOn (lowerCut x1 x2 y1 y2 x y) 0 1 (2 * (x2 - x1)) := by
    rw [show 2 * (x2 - x1) = 2 * ((x2 - x) - (x1 - x)) by ring]
    rcases le_total y y1 with hy | hy
    · refine hasTVBoundOn_of_antitoneOn_Ioc zero_le_one
        (fun s _ => lowerCut_mem_Icc hx) ?_
      intro s1 hs1 s2 hs2 h12
      simp only [lowerCut, hs1.1, hs2.1, ↓reduceIte]
      exact clamp_mono (div_const_pos_antitoneOn (sub_nonneg.mpr hy) hs1 hs2 h12)
    · refine hasTVBoundOn_of_monotoneOn_Ioc zero_le_one
        (fun s _ => lowerCut_mem_Icc hx) ?_
      intro s1 hs1 s2 hs2 h12
      simp only [lowerCut, hs1.1, hs2.1, ↓reduceIte]
      exact clamp_mono (div_const_neg_monotoneOn (sub_nonpos.mpr hy) hs1 hs2 h12)
  have h10 : HasTVBoundOn (lowerCut x1 x2 y1 y2 x y) (-1) 0 (2 * (x2 - x1)) := by
    rw [show 2 * (x2 - x1) = 2 * ((x2 - x) - (x1 - x)) by ring]
    rcases le_total y y2 with hy | hy
    · refine hasTVBoundOn_of_antitoneOn_Ico (by norm_num)
        (fun s _ => lowerCut_mem_Icc hx) ?_
      intro s1 hs1 s2 hs2 h12
      simp only [lowerCut, not_lt.mpr hs1.2.le, not_lt.mpr hs2.2.le, hs1.2, hs2.2, ↓reduceIte]
      exact clamp_mono (div_const_neg_interval_mono (sub_nonneg.mpr hy) hs1 hs2 h12)
    · refine hasTVBoundOn_of_monotoneOn_Ico (by norm_num)
        (fun s _ => lowerCut_mem_Icc hx) ?_
      intro s1 hs1 s2 hs2 h12
      simp only [lowerCut, not_lt.mpr hs1.2.le, not_lt.mpr hs2.2.le, hs1.2, hs2.2, ↓reduceIte]
      exact clamp_mono (div_const_neg_interval_anti (sub_nonpos.mpr hy) hs1 hs2 h12)
  rw [show 4 * (x2 - x1) = 2 * (x2 - x1) + 2 * (x2 - x1) by ring]
  exact hasTVBoundOn_split (by norm_num) zero_le_one h10 h01

theorem chordLength_hasTVBound {x1 x2 y1 y2 x y : ℝ} (hx : x1 ≤ x2) :
    HasTVBound (chordLength x1 x2 y1 y2 x y) (8 * (x2 - x1)) := by
  rw [hasTVBound_iff_hasTVBoundOn]
  have hdiff := hasTVBoundOn_sub (upperCut_hasTVBoundOn (y1 := y1) (y2 := y2) (x := x) (y := y) hx)
    (lowerCut_hasTVBoundOn (y1 := y1) (y2 := y2) (x := x) (y := y) hx)
  have hmax := hasTVBoundOn_max (hasTVBoundOn_const 0 (-1) 1) hdiff
  change HasTVBoundOn (chordLength x1 x2 y1 y2 x y) (-1) 1
    (0 + (4 * (x2 - x1) + 4 * (x2 - x1))) at hmax
  exact hasTVBoundOn_mono hmax (by linarith)

theorem chordLength_hasTVBound_ten {x1 x2 y1 y2 x y : ℝ}
    (hx : x1 ≤ x2) (hw : x2 - x1 ≤ 1) :
    HasTVBound (chordLength x1 x2 y1 y2 x y) 10 :=
  hasTVBoundOn_mono (chordLength_hasTVBound hx) (by linarith)

/-- Corollary 2.2a: Squared piecewise-constant chord density over K sub-rectangles
with weights bounded by B and disjoint total chord length at most 1 has total variation
bounded by 40 * K * B^2 (in fact 16 * K * B^2). -/
theorem piecewise_chord_sq_hasTVBound {ι : Type*} (S : Finset ι)
    (x1 x2 y1 y2 : ι → ℝ) (w : ι → ℝ) (x y B : ℝ)
    (hB : 0 ≤ B)
    (hx : ∀ j ∈ S, x1 j ≤ x2 j)
    (hw1 : ∀ j ∈ S, x2 j - x1 j ≤ 1)
    (hweight : ∀ j ∈ S, |w j| ≤ B)
    (hdisj : ∀ s ∈ Icc (-1 : ℝ) 1,
      (∑ j ∈ S, chordLength (x1 j) (x2 j) (y1 j) (y2 j) x y s) ≤ 1) :
    HasTVBound (fun s => (∑ j ∈ S, w j * chordLength (x1 j) (x2 j) (y1 j) (y2 j) x y s) ^ 2)
      (40 * (S.card : ℝ) * B ^ 2) := by
  let L : ι → ℝ → ℝ := fun j s => chordLength (x1 j) (x2 j) (y1 j) (y2 j) x y s
  let F : ℝ → ℝ := fun s => ∑ j ∈ S, w j * L j s
  have hV_each : ∀ j ∈ S, HasTVBoundOn (L j) (-1) 1 8 := by
    intro j hj
    exact hasTVBoundOn_mono (chordLength_hasTVBound (hx j hj)) (by linarith [hw1 j hj])
  have hV_sum : HasTVBoundOn F (-1) 1 (∑ j ∈ S, |w j| * (8 : ℝ)) :=
    hasTVBoundOn_sum S w L (-1) 1 (fun _ => 8) hV_each
  have hV_le : ∑ j ∈ S, |w j| * (8 : ℝ) ≤ 8 * (S.card : ℝ) * B := by
    calc
      ∑ j ∈ S, |w j| * (8 : ℝ)
          ≤ ∑ _ ∈ S, B * (8 : ℝ) :=
        Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hweight j hj) (by norm_num)
      _ = (S.card : ℝ) * (B * 8) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = 8 * (S.card : ℝ) * B := by ring
  have hF_tv : HasTVBoundOn F (-1) 1 (8 * (S.card : ℝ) * B) :=
    hasTVBoundOn_mono hV_sum hV_le
  have hF_bound : ∀ s ∈ Icc (-1 : ℝ) 1, |F s| ≤ B := by
    intro s hs
    calc
      |∑ j ∈ S, w j * L j s|
          ≤ ∑ j ∈ S, |w j * L j s| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ S, |w j| * L j s := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [abs_mul, abs_of_nonneg (chordLength_bounds (hx j hj)).1]
      _ ≤ ∑ j ∈ S, B * L j s := by
        refine Finset.sum_le_sum fun j hj => ?_
        exact mul_le_mul_of_nonneg_right (hweight j hj) (chordLength_bounds (hx j hj)).1
      _ = B * ∑ j ∈ S, L j s := by rw [← Finset.mul_sum]
      _ ≤ B * 1 := mul_le_mul_of_nonneg_left (hdisj s hs) hB
      _ = B := mul_one B
  have hsq := hasTVBoundOn_sq hF_tv hF_bound
  rw [hasTVBound_iff_hasTVBoundOn]
  refine hasTVBoundOn_mono hsq ?_
  have hKB : 0 ≤ (S.card : ℝ) * B ^ 2 := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg B)
  linarith [show 2 * B * (8 * (S.card : ℝ) * B) = 16 * ((S.card : ℝ) * B ^ 2) by ring,
    show 40 * (S.card : ℝ) * B ^ 2 = 40 * ((S.card : ℝ) * B ^ 2) by ring]

end RadonTotalVariation

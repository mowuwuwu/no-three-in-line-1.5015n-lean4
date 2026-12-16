import TotientRadonConstant
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Lemma 2.2: Coprime slope equidistribution on [-1, 1] for bounded total
variation functions, built on TotientRadonConstant and EulerTotientAsymptotic. -/

open ArithmeticFunction MeasureTheory Set
open NoThreeInLine.TotientAsymptotic TotientRadonConstant
open scoped BigOperators

namespace CoprimeSlopeEquidistribution

/-- Bounded total variation on [-1, 1] expressed via monotone partitions. -/
def HasTVBound (F : ℝ → ℝ) (V : ℝ) : Prop :=
  ∀ (n : ℕ) (s : ℕ → ℝ), Monotone s → s 0 = -1 → s n = 1 →
    (∑ i ∈ Finset.range n, |F (s (i + 1)) - F (s i)|) ≤ V

theorem totient_Ioc_error_le_eighteen {A m : ℕ} (hA : 1 ≤ A) (hAm : A ≤ m) :
    |(∑ a ∈ Finset.Ioc A m, (Nat.totient a : ℝ) / (a : ℝ) ^ 2) -
        (6 / Real.pi ^ 2) * Real.log ((m : ℝ) / A)| ≤ 18 := by
  have hdisj : Disjoint (Finset.Icc 1 A) (Finset.Ioc A m) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Finset.mem_Icc] at hx₁
    rw [Finset.mem_Ioc] at hx₂
    omega
  have hunion : Finset.Icc 1 A ∪ Finset.Ioc A m = Finset.Icc 1 m := by
    ext x
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hsum : (∑ a ∈ Finset.Ioc A m, (Nat.totient a : ℝ) / (a : ℝ) ^ 2) =
      totientRecipSumR m - totientRecipSumR A := by
    unfold totientRecipSumR
    have hadd := Finset.sum_union hdisj (f := fun a => (Nat.totient a : ℝ) / (a : ℝ) ^ 2)
    rw [hunion] at hadd
    linarith
  have hm : 1 ≤ m := hA.trans hAm
  have hAm_pos : (0 : ℝ) < A := by exact_mod_cast hA
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hlog : Real.log ((m : ℝ) / A) = Real.log (m : ℝ) - Real.log (A : ℝ) :=
    Real.log_div hm_pos.ne' hAm_pos.ne'
  have em := reciprocal_totient_error_le_nine hm
  have eA := reciprocal_totient_error_le_nine hA
  rw [hsum, hlog]
  rw [abs_le] at em eA ⊢
  constructor <;> linarith [em.1, em.2, eA.1, eA.2]

theorem card_Ioc_coprime (a : ℕ) (ha : 1 ≤ a) :
    ((Finset.Ioc (-(a : ℤ)) (a : ℤ)).filter fun b => Nat.Coprime a b.natAbs).card =
      2 * Nat.totient a := by
  rcases eq_or_lt_of_le ha with rfl | ha1
  · decide
  · let S := (Finset.Ioc (-(a : ℤ)) (a : ℤ)).filter fun b => Nat.Coprime a b.natAbs
    let posS := (Finset.Ico (1 : ℤ) a).filter fun b => Nat.Coprime a b.natAbs
    let negS := (Finset.Ioc (-(a : ℤ)) (-1)).filter fun b => Nat.Coprime a b.natAbs
    have hnot0 : ¬ Nat.Coprime a (0 : ℤ).natAbs := by
      simp [Nat.coprime_zero_right]
      omega
    have hnota : ¬ Nat.Coprime a (a : ℤ).natAbs := by
      simp [Nat.coprime_self]
      omega
    have hpart : S = posS ∪ negS := by
      ext b
      simp only [S, posS, negS, Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨hlo, hhi⟩, hcop⟩
        rcases lt_trichotomy b 0 with hb | rfl | hb
        · exact Or.inr ⟨⟨hlo, by omega⟩, hcop⟩
        · exact absurd hcop hnot0
        · have hba : b ≠ (a : ℤ) := by
            rintro rfl
            exact hnota (by simpa using hcop)
          exact Or.inl ⟨⟨by omega, lt_of_le_of_ne hhi hba⟩, hcop⟩
      · rintro (⟨⟨hlo, hhi⟩, hcop⟩ | ⟨⟨hlo, hhi⟩, hcop⟩)
        · exact ⟨⟨by omega, hhi.le⟩, hcop⟩
        · exact ⟨⟨hlo, by omega⟩, hcop⟩
    have hdisj : Disjoint posS negS := by
      rw [Finset.disjoint_left]
      intro b hb1 hb2
      have h1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hb1).1).1
      have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hb2).1).2
      omega
    have hneg_eq : negS.card = posS.card := by
      refine Finset.card_bij (fun b _ => -b) ?_ ?_ ?_
      · intro b hb
        obtain ⟨hbI, hcop⟩ := Finset.mem_filter.mp hb
        obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hbI
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
        simpa [Int.natAbs_neg] using hcop
      · intro b₁ _ b₂ _ h
        omega
      · intro b hb
        obtain ⟨hbI, hcop⟩ := Finset.mem_filter.mp hb
        obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hbI
        refine ⟨-b, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩, by omega⟩
        simpa [Int.natAbs_neg] using hcop
    have hpos_eq : posS.card = Nat.totient a := by
      rw [Nat.totient_eq_card_coprime]
      refine Finset.card_bij (fun b _ => b.natAbs) ?_ ?_ ?_
      · intro b hb
        obtain ⟨hbI, hcop⟩ := Finset.mem_filter.mp hb
        obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hbI
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hcop⟩
      · intro b₁ hb₁ b₂ hb₂ h
        have h1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hb₁).1).1
        have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hb₂).1).1
        omega
      · intro k hk
        obtain ⟨hkR, hcop⟩ := Finset.mem_filter.mp hk
        have hklt : k < a := Finset.mem_range.mp hkR
        have hk0 : k ≠ 0 := by
          rintro rfl
          simp at hcop
          omega
        refine ⟨(k : ℤ), Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩, ?_⟩
        · simpa using hcop
        · simp
    change S.card = 2 * Nat.totient a
    rw [hpart, Finset.card_union_of_disjoint hdisj, hneg_eq, hpos_eq]
    ring

private theorem tv_bound_interval_diff {F : ℝ → ℝ} {V : ℝ} (htv : HasTVBound F V)
    {a b : ℝ} (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    |F b - F a| ≤ V := by
  let s : ℕ → ℝ
    | 0 => -1
    | 1 => a
    | 2 => b
    | _ + 3 => 1
  have hmono : Monotone s := by
    apply monotone_nat_of_le_succ
    intro n
    rcases n with _ | _ | _ | n <;> simp [s, ha, hab, hb]
  have hsum := htv 3 s hmono rfl rfl
  have hterm : |F b - F a| ≤ ∑ i ∈ Finset.range 3, |F (s (i + 1)) - F (s i)| := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    have h0 : 0 ≤ |F (s 1) - F (s 0)| := abs_nonneg _
    have h2 : 0 ≤ |F (s 3) - F (s 2)| := abs_nonneg _
    change |F (s 2) - F (s 1)| ≤ _
    linarith
  exact hterm.trans hsum

theorem riemann_sum_tv_bound (F : ℝ → ℝ) (V : ℝ) (_hV : 0 ≤ V)
    (htv : HasTVBound F V) (hint : IntervalIntegrable F volume (-1) 1)
    (k : ℕ) (hk : 1 ≤ k) :
    |(1 / (k : ℝ)) * (∑ l ∈ Finset.Ioc (-(k : ℤ)) (k : ℤ), F ((l : ℝ) / k)) -
        ∫ s in (-1 : ℝ)..1, F s| ≤ V / k := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  let pts : ℕ → ℝ := fun j => -1 + (j : ℝ) / k
  have hpts0 : pts 0 = -1 := by simp [pts]
  have hptsTop : pts (2 * k) = 1 := by
    simp only [pts, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hkpos.ne']
    ring
  have hptsMono : Monotone pts := by
    intro i j hij
    dsimp [pts]
    gcongr
  have hptsStep (j : ℕ) : pts (j + 1) - pts j = 1 / (k : ℝ) := by
    dsimp [pts]
    push_cast
    ring
  have hpts_mem {j : ℕ} (hj : j ≤ 2 * k) : pts j ∈ Icc (-1 : ℝ) 1 := by
    rw [← hpts0, ← hptsTop]
    exact ⟨hptsMono (Nat.zero_le j), hptsMono hj⟩
  have hint_sub {j : ℕ} (hj : j < 2 * k) :
      IntervalIntegrable F volume (pts j) (pts (j + 1)) := by
    refine hint.mono_set ?_
    rw [Set.uIcc_of_le (hptsMono (Nat.le_succ j)), Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact Icc_subset_Icc (hpts_mem hj.le).1 (hpts_mem (Nat.succ_le_of_lt hj)).2
  have hriem_eq : (∑ l ∈ Finset.Ioc (-(k : ℤ)) (k : ℤ), F ((l : ℝ) / k)) =
      ∑ j ∈ Finset.range (2 * k), F (pts (j + 1)) := by
    refine Finset.sum_bij (fun l _ => (l + k - 1).toNat) ?_ ?_ ?_ ?_
    · intro l hl
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hl
      rw [Finset.mem_range]
      omega
    · intro l₁ hl₁ l₂ hl₂ h
      obtain ⟨h1, _⟩ := Finset.mem_Ioc.mp hl₁
      obtain ⟨h2, _⟩ := Finset.mem_Ioc.mp hl₂
      omega
    · intro j hj
      rw [Finset.mem_range] at hj
      refine ⟨(j : ℤ) - k + 1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩
      omega
    · intro l hl
      obtain ⟨hlo, _⟩ := Finset.mem_Ioc.mp hl
      have hcast : (((l + k - 1).toNat + 1 : ℕ) : ℝ) = (l : ℝ) + k := by
        have hnat : ((l + k - 1).toNat + 1 : ℤ) = l + k := by omega
        exact_mod_cast hnat
      dsimp [pts]
      rw [hcast]
      field_simp [hkpos.ne']
      ring
  have hint_split : ∀ m ≤ 2 * k,
      (∫ s in (-1 : ℝ)..(pts m), F s) =
        ∑ j ∈ Finset.range m, ∫ s in (pts j)..(pts (j + 1)), F s := by
    intro m
    induction m with
    | zero => simp [hpts0]
    | succ m ih =>
      intro hm
      have hm0 : m ≤ 2 * k := Nat.le_of_succ_le hm
      rw [Finset.sum_range_succ, ← ih hm0]
      have ha : IntervalIntegrable F volume (-1) (pts m) := by
        refine hint.mono_set ?_
        rw [Set.uIcc_of_le (hpts_mem hm0).1, Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        exact Icc_subset_Icc le_rfl (hpts_mem hm0).2
      have hb : IntervalIntegrable F volume (pts m) (pts (m + 1)) := hint_sub hm
      exact (intervalIntegral.integral_add_adjacent_intervals ha hb).symm
  have hfull_int : (∫ s in (-1 : ℝ)..1, F s) =
      ∑ j ∈ Finset.range (2 * k), ∫ s in (pts j)..(pts (j + 1)), F s := by
    simpa [hptsTop] using hint_split (2 * k) le_rfl
  let S (j : ℕ) : Set ℝ := (fun s => |F (pts (j + 1)) - F s|) '' Icc (pts j) (pts (j + 1))
  let osc (j : ℕ) : ℝ := sSup (S j)
  have hS_ne (j : ℕ) : (S j).Nonempty :=
    ⟨0, pts (j + 1), ⟨hptsMono (Nat.le_succ j), le_rfl⟩, by simp⟩
  have hS_bdd {j : ℕ} (hj : j < 2 * k) : BddAbove (S j) := by
    refine ⟨V, ?_⟩
    rintro y ⟨s, hs, rfl⟩
    have hlo : -1 ≤ s := (hpts_mem hj.le).1.trans hs.1
    have hhi : pts (j + 1) ≤ 1 := (hpts_mem (Nat.succ_le_of_lt hj)).2
    exact tv_bound_interval_diff htv hlo hs.2 hhi
  have hterm_le {j : ℕ} (hj : j < 2 * k) :
      |(1 / (k : ℝ)) * F (pts (j + 1)) - ∫ s in (pts j)..(pts (j + 1)), F s| ≤
        (1 / (k : ℝ)) * osc j := by
    have hconst : (1 / (k : ℝ)) * F (pts (j + 1)) =
        ∫ _s in (pts j)..(pts (j + 1)), F (pts (j + 1)) := by
      rw [intervalIntegral.integral_const, hptsStep j, smul_eq_mul]
    rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const (hint_sub hj)]
    have hab : pts j ≤ pts (j + 1) := hptsMono (Nat.le_succ j)
    have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
      (f := fun s => F (pts (j + 1)) - F s) hab
    have h2 : (∫ s in (pts j)..(pts (j + 1)), |F (pts (j + 1)) - F s|) ≤
        ∫ _s in (pts j)..(pts (j + 1)), osc j := by
      apply intervalIntegral.integral_mono_on hab
        ((intervalIntegrable_const.sub (hint_sub hj)).abs) intervalIntegrable_const
      intro s hs
      exact le_csSup (hS_bdd hj) ⟨s, hs, rfl⟩
    rw [intervalIntegral.integral_const, hptsStep j, smul_eq_mul] at h2
    exact h1.trans h2
  have hosc_sum : ∑ j ∈ Finset.range (2 * k), osc j ≤ V := by
    apply le_of_forall_pos_le_add
    intro ε hε
    let δ : ℝ := ε / (2 * k)
    have hδ : 0 < δ := div_pos hε (by positivity)
    have hchoice : ∀ j ∈ Finset.range (2 * k),
        ∃ x ∈ Icc (pts j) (pts (j + 1)), osc j - δ < |F (pts (j + 1)) - F x| := by
      intro j hj
      have hj' : j < 2 * k := Finset.mem_range.mp hj
      obtain ⟨y, hyS, hy⟩ := exists_lt_of_lt_csSup (hS_ne j) (show osc j - δ < osc j by linarith)
      obtain ⟨x, hx, rfl⟩ := hyS
      exact ⟨x, hx, hy⟩
    choose x hxMem hxGt using hchoice
    let x' : ℕ → ℝ := fun j => if hj : j < 2 * k then x j (Finset.mem_range.mpr hj) else 1
    let seq : ℕ → ℝ := fun n =>
      if n < 4 * k then
        if n % 2 = 0 then pts (n / 2) else x' (n / 2)
      else 1
    have hseq0 : seq 0 = -1 := by
      simp [seq, show 0 < 4 * k by omega, hpts0]
    have hseqTop : seq (4 * k) = 1 := by simp [seq]
    have hseqMono : Monotone seq := by
      apply monotone_nat_of_le_succ
      intro n
      by_cases hn1 : n < 4 * k
      · by_cases hn2 : n + 1 < 4 * k
        · rcases Nat.mod_two_eq_zero_or_one n with hpar | hpar
          · have hpar1 : (n + 1) % 2 = 1 := by omega
            have hdiv : (n + 1) / 2 = n / 2 := by omega
            have hjk : n / 2 < 2 * k := by omega
            simp only [seq, ite_eq_left hn1, ite_eq_left hn2, hpar, ite_true, hpar1,
              one_ne_zero, ite_false, hdiv, x', dite_eq_left hjk]
            exact (hxMem (n / 2) (Finset.mem_range.mpr hjk)).1
          · have hpar1 : (n + 1) % 2 = 0 := by omega
            have hdiv : (n + 1) / 2 = n / 2 + 1 := by omega
            have hjk : n / 2 < 2 * k := by omega
            simp only [seq, ite_eq_left hn1, ite_eq_left hn2, hpar, one_ne_zero, ite_false,
              hpar1, ite_true, hdiv, x', dite_eq_left hjk]
            exact (hxMem (n / 2) (Finset.mem_range.mpr hjk)).2
        · have hnEq : n = 4 * k - 1 := by omega
          have hpar : n % 2 = 1 := by omega
          have hdiv : n / 2 = 2 * k - 1 := by omega
          have hjk : n / 2 < 2 * k := by omega
          simp only [seq, ite_eq_left hn1, ite_eq_right hn2, hpar, one_ne_zero, ite_false,
            x', dite_eq_left hjk]
          have hmem := (hxMem (n / 2) (Finset.mem_range.mpr hjk)).2
          exact hmem.trans_eq (by rw [hdiv, show 2 * k - 1 + 1 = 2 * k by omega, hptsTop])
      · simp [seq, ite_eq_right hn1, ite_eq_right (show ¬ n + 1 < 4 * k by omega)]
    have htvSeq := htv (4 * k) seq hseqMono hseq0 hseqTop
    have hsub_sum : ∑ j ∈ Finset.range (2 * k), |F (pts (j + 1)) - F (x' j)| ≤
        ∑ i ∈ Finset.range (4 * k), |F (seq (i + 1)) - F (seq i)| := by
      have hinj : ∀ j ∈ Finset.range (2 * k), 2 * j + 1 ∈ Finset.range (4 * k) := by
        intro j hj
        rw [Finset.mem_range] at hj ⊢
        omega
      calc
        _ = ∑ j ∈ Finset.range (2 * k), |F (seq ((2 * j + 1) + 1)) - F (seq (2 * j + 1))| := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj' : j < 2 * k := Finset.mem_range.mp hj
          have h21 : 2 * j + 1 < 4 * k := by omega
          have hdiv1 : (2 * j + 1) / 2 = j := by omega
          have hpar1 : (2 * j + 1) % 2 = 1 := by omega
          have hs1 : seq (2 * j + 1) = x' j := by
            simp [seq, h21, hpar1, hdiv1]
          have hs2 : seq ((2 * j + 1) + 1) = pts (j + 1) := by
            by_cases h22 : 2 * j + 2 < 4 * k
            · have hpar2 : (2 * j + 2) % 2 = 0 := by omega
              have hdiv2 : (2 * j + 2) / 2 = j + 1 := by omega
              simp [seq, h22, hpar2, hdiv2]
            · have hjlast : j + 1 = 2 * k := by omega
              simp [seq, h22, hjlast, hptsTop]
          rw [hs1, hs2]
        _ = ∑ i ∈ (Finset.range (2 * k)).image (fun j => 2 * j + 1),
              |F (seq (i + 1)) - F (seq i)| := by
          symm
          exact Finset.sum_image (f := fun i => |F (seq (i + 1)) - F (seq i)|)
            (fun a _ b _ h => by omega)
        _ ≤ ∑ i ∈ Finset.range (4 * k), |F (seq (i + 1)) - F (seq i)| := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro i hi
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
            exact hinj j hj
          · intro i _ _
            exact abs_nonneg _
    have hlt_sum : ∑ j ∈ Finset.range (2 * k), (osc j - δ) ≤
        ∑ j ∈ Finset.range (2 * k), |F (pts (j + 1)) - F (x' j)| := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' : j < 2 * k := Finset.mem_range.mp hj
      simpa [x', hj'] using (hxGt j hj).le
    have hleft : ∑ j ∈ Finset.range (2 * k), (osc j - δ) =
        (∑ j ∈ Finset.range (2 * k), osc j) - ε := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      dsimp [δ]
      push_cast
      field_simp [hkpos.ne']
    linarith [htvSeq]
  rw [hriem_eq, hfull_int, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ Finset.range (2 * k), |(1 / (k : ℝ)) * F (pts (j + 1)) -
        ∫ s in (pts j)..(pts (j + 1)), F s| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range (2 * k), (1 / (k : ℝ)) * osc j :=
      Finset.sum_le_sum fun j hj => hterm_le (Finset.mem_range.mp hj)
    _ = (1 / (k : ℝ)) * ∑ j ∈ Finset.range (2 * k), osc j := (Finset.mul_sum _ _ _).symm
    _ ≤ (1 / (k : ℝ)) * V := mul_le_mul_of_nonneg_left hosc_sum (by positivity)
    _ = V / k := by ring

private lemma sum_divisors_moebius_real (n : ℕ) (hn : 0 < n) :
    (∑ d ∈ n.divisors, (moebius d : ℝ)) = if n = 1 then 1 else 0 := by
  have h1 : ∀ m : ℕ, m > 0 → ∑ d ∈ m.divisors, (if d = 1 then (1 : ℤ) else 0) = (1 : ℤ) := by
    intro m hm
    rw [Finset.sum_eq_single 1]
    · simp
    · intro d _ hd
      simp [hd]
    · intro hnot
      exact absurd (Nat.one_mem_divisors.mpr hm.ne') hnot
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun m => if m = 1 then (1 : ℤ) else 0) (g := fun _ => (1 : ℤ))).mp h1 n hn
  have hZ : (∑ d ∈ n.divisors, (moebius d : ℤ)) = if n = 1 then 1 else 0 := by
    have hdiag := Nat.sum_divisorsAntidiagonal (f := fun d _q => (moebius d : ℤ) * (1 : ℤ)) (n := n)
    simp only [mul_one] at hdiag hinv
    rw [← hdiag]
    exact_mod_cast hinv
  have hR := congrArg (Int.cast (R := ℝ)) hZ
  push_cast at hR
  split_ifs at hR ⊢ <;> simpa using hR

theorem mobius_coprime_slope_expansion (g : ℝ → ℝ) {A m : ℕ} (hA : 1 ≤ A) (hAm : A ≤ m) :
    (∑ a ∈ Finset.Ioc A m, (1 / (2 * (a : ℝ) ^ 2)) *
        ∑ b ∈ (Finset.Ioc (-(a : ℤ)) (a : ℤ)).filter (fun b => Nat.Coprime a b.natAbs),
          g ((b : ℝ) / a)) =
      ∑ d ∈ Finset.Icc 1 m, ((moebius d : ℝ) / (2 * (d : ℝ) ^ 2)) *
        ∑ k ∈ Finset.Ioc (A / d) (m / d), (1 / (k : ℝ) ^ 2) *
          ∑ l ∈ Finset.Ioc (-(k : ℤ)) (k : ℤ), g ((l : ℝ) / k) := by
  have hLHS :
      (∑ a ∈ Finset.Ioc A m, (1 / (2 * (a : ℝ) ^ 2)) *
          ∑ b ∈ (Finset.Ioc (-(a : ℤ)) (a : ℤ)).filter (fun b => Nat.Coprime a b.natAbs),
            g ((b : ℝ) / a)) =
        ∑ a ∈ Finset.Ioc A m, ∑ b ∈ Finset.Ioc (-(a : ℤ)) (a : ℤ),
          ∑ d ∈ (Nat.gcd a b.natAbs).divisors,
            ((moebius d : ℝ) / (2 * (a : ℝ) ^ 2)) * g ((b : ℝ) / a) := by
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha_pos : 0 < a := lt_of_le_of_lt (Nat.zero_le A) (Finset.mem_Ioc.mp ha).1
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hgcd_pos : 0 < Nat.gcd a b.natAbs := Nat.gcd_pos_of_pos_left b.natAbs ha_pos
    have hcop := sum_divisors_moebius_real (Nat.gcd a b.natAbs) hgcd_pos
    rw [← Finset.sum_mul, show (∑ d ∈ (Nat.gcd a b.natAbs).divisors, (moebius d : ℝ) / (2 * (a : ℝ) ^ 2)) =
        (∑ d ∈ (Nat.gcd a b.natAbs).divisors, (moebius d : ℝ)) / (2 * (a : ℝ) ^ 2) by
      rw [← Finset.sum_div], hcop]
    split_ifs with h
    · change (1 / (2 * (a : ℝ) ^ 2)) * g ((b : ℝ) / a) = _
      ring
    · change (1 / (2 * (a : ℝ) ^ 2)) * 0 = _
      simp
  rw [hLHS]
  have hRHS :
      (∑ d ∈ Finset.Icc 1 m, ((moebius d : ℝ) / (2 * (d : ℝ) ^ 2)) *
          ∑ k ∈ Finset.Ioc (A / d) (m / d), (1 / (k : ℝ) ^ 2) *
            ∑ l ∈ Finset.Ioc (-(k : ℤ)) (k : ℤ), g ((l : ℝ) / k)) =
        ∑ d ∈ Finset.Icc 1 m, ∑ k ∈ Finset.Ioc (A / d) (m / d),
          ∑ l ∈ Finset.Ioc (-(k : ℤ)) (k : ℤ),
            ((moebius d : ℝ) / (2 * ((d * k : ℕ) : ℝ) ^ 2)) * g ((l : ℝ) / k) := by
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    push_cast
    ring
  rw [hRHS]
  simp_rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ => ⟨x.2.2, ⟨x.1 / x.2.2, x.2.1 / (x.2.2 : ℤ)⟩⟩) ?_ ?_ ?_ ?_
  · rintro ⟨a, ⟨b, d⟩⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_Icc, Nat.mem_divisors] at hx ⊢
    rcases hx with ⟨⟨haA, ham⟩, ⟨⟨hblo, hbhi⟩, ⟨hd_dvd, _⟩⟩⟩
    have ha_pos : 0 < a := by omega
    have hd_a : d ∣ a := hd_dvd.trans (Nat.gcd_dvd_left a b.natAbs)
    have hd_b : d ∣ b.natAbs := hd_dvd.trans (Nat.gcd_dvd_right a b.natAbs)
    have hd_bz : (d : ℤ) ∣ b := Int.natCast_dvd.mpr hd_b
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_a ha_pos
    have hd_le_m : d ≤ m := (Nat.le_of_dvd ha_pos hd_a).trans ham
    have hmul_a : d * (a / d) = a := Nat.mul_div_cancel' hd_a
    have hmul_b : (d : ℤ) * (b / (d : ℤ)) = b := Int.mul_ediv_cancel' hd_bz
    have hk_gt : A / d < a / d := by
      by_contra hle
      have : a ≤ d * (A / d) := by
        rw [← hmul_a]
        exact Nat.mul_le_mul_left d (Nat.le_of_not_lt hle)
      have : a ≤ A := this.trans (Nat.mul_div_le A d)
      omega
    have hk_le : a / d ≤ m / d := Nat.div_le_div_right ham
    have hl_lo : -((a / d : ℕ) : ℤ) < b / (d : ℤ) := by
      have : (d : ℤ) * (-((a / d : ℕ) : ℤ)) < (d : ℤ) * (b / (d : ℤ)) := by
        rw [hmul_b]
        have : -((d * (a / d) : ℕ) : ℤ) = (d : ℤ) * (-((a / d : ℕ) : ℤ)) := by push_cast; ring
        rw [hmul_a] at this
        linarith
      exact Int.lt_of_mul_lt_mul_left this (by omega)
    have hl_hi : b / (d : ℤ) ≤ ((a / d : ℕ) : ℤ) := by
      have : (d : ℤ) * (b / (d : ℤ)) ≤ (d : ℤ) * ((a / d : ℕ) : ℤ) := by
        rw [hmul_b]
        have : ((d * (a / d) : ℕ) : ℤ) = (d : ℤ) * ((a / d : ℕ) : ℤ) := by push_cast; ring
        rw [hmul_a] at this
        linarith
      exact Int.le_of_mul_le_mul_left this (by omega)
    exact ⟨⟨hd_pos, hd_le_m⟩, ⟨⟨hk_gt, hk_le⟩, ⟨hl_lo, hl_hi⟩⟩⟩
  · rintro ⟨a₁, ⟨b₁, d₁⟩⟩ hx₁ ⟨a₂, ⟨b₂, d₂⟩⟩ hx₂ heq
    simp only [Finset.mem_sigma, Finset.mem_Ioc, Nat.mem_divisors] at hx₁ hx₂
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    rcases heq with ⟨hd_eq, hkl_eq⟩
    subst hd_eq
    have hk12 : a₁ / d₁ = a₂ / d₁ := hkl_eq.1
    have hl12 : b₁ / (d₁ : ℤ) = b₂ / (d₁ : ℤ) := hkl_eq.2
    have ha1_eq : d₁ * (a₁ / d₁) = a₁ :=
      Nat.mul_div_cancel' (hx₁.2.2.1.trans (Nat.gcd_dvd_left a₁ b₁.natAbs))
    have ha2_eq : d₁ * (a₂ / d₁) = a₂ :=
      Nat.mul_div_cancel' (hx₂.2.2.1.trans (Nat.gcd_dvd_left a₂ b₂.natAbs))
    have hb1_eq : (d₁ : ℤ) * (b₁ / (d₁ : ℤ)) = b₁ :=
      Int.mul_ediv_cancel' (Int.natCast_dvd.mpr (hx₁.2.2.1.trans (Nat.gcd_dvd_right a₁ b₁.natAbs)))
    have hb2_eq : (d₁ : ℤ) * (b₂ / (d₁ : ℤ)) = b₂ :=
      Int.mul_ediv_cancel' (Int.natCast_dvd.mpr (hx₂.2.2.1.trans (Nat.gcd_dvd_right a₂ b₂.natAbs)))
    have ha_eq : a₁ = a₂ := by rw [← ha1_eq, ← ha2_eq, hk12]
    have hb_eq : b₁ = b₂ := by rw [← hb1_eq, ← hb2_eq, hl12]
    subst ha_eq hb_eq
    rfl
  · rintro ⟨d, ⟨k, l⟩⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ioc] at hy
    rcases hy with ⟨⟨hd1, hdm⟩, ⟨⟨hkA, hkm⟩, ⟨hllo, hlhi⟩⟩⟩
    have ha_gt : A < d * k := by
      have := Nat.lt_div_mul_add (a := A) (b := d) hd1
      nlinarith
    have ha_le : d * k ≤ m := (Nat.mul_le_mul_left d hkm).trans (Nat.mul_div_le m d)
    have hblo : -((d * k : ℕ) : ℤ) < (d : ℤ) * l := by
      have : (d : ℤ) * (-(k : ℤ)) < (d : ℤ) * l :=
        Int.mul_lt_mul_of_pos_left hllo (by exact_mod_cast hd1)
      push_cast
      linarith
    have hbhi : (d : ℤ) * l ≤ ((d * k : ℕ) : ℤ) := by
      have : (d : ℤ) * l ≤ (d : ℤ) * (k : ℤ) :=
        Int.mul_le_mul_of_nonneg_left hlhi (by omega)
      push_cast
      linarith
    refine ⟨⟨d * k, ⟨(d : ℤ) * l, d⟩⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_Ioc, Nat.mem_divisors]
      refine ⟨⟨ha_gt, ha_le⟩, ⟨⟨hblo, hbhi⟩, ⟨Nat.dvd_gcd (dvd_mul_right d k) ?_, ?_⟩⟩⟩
      · exact Int.natCast_dvd.mp (dvd_mul_right (d : ℤ) l)
      · exact Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _ (by omega))
    · simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]
      exact ⟨by simpa using Nat.mul_div_cancel_left k hd1,
        Int.mul_ediv_cancel_left l (by omega)⟩
  · rintro ⟨a, ⟨b, d⟩⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_Ioc, Nat.mem_divisors] at hx
    rcases hx with ⟨⟨haA, _⟩, ⟨_, ⟨hd_dvd, _⟩⟩⟩
    have ha_pos : 0 < a := by omega
    have hd_a : d ∣ a := hd_dvd.trans (Nat.gcd_dvd_left a b.natAbs)
    have hd_b : (d : ℤ) ∣ b := Int.natCast_dvd.mpr (hd_dvd.trans (Nat.gcd_dvd_right a b.natAbs))
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_a ha_pos
    have hmul_a : (a : ℝ) = (d : ℝ) * ((a / d : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' hd_a).symm
    have hmul_b : (b : ℝ) = (d : ℝ) * ((b / (d : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast (Int.mul_ediv_cancel' hd_b).symm
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    have hk_eq : (d * (a / d) : ℕ) = a := Nat.mul_div_cancel' hd_a
    rw [hk_eq]
    congr 1
    rw [hmul_b, hmul_a]
    field_simp [hd0]

/-- Lemma 2.2: Coprime slope equidistribution for bounded total variation functions. -/
theorem coprime_slope_equidistribution (F : ℝ → ℝ) (M V : ℝ)
    (hM : 0 ≤ M) (hV : 0 ≤ V)
    (hbound : ∀ s ∈ Icc (-1 : ℝ) 1, 0 ≤ F s ∧ F s ≤ M)
    (htv : HasTVBound F V) (hint : IntervalIntegrable F volume (-1) 1)
    {A m : ℕ} (hA : 1 ≤ A) (hAm : A ≤ m) :
    |(∑ a ∈ Finset.Ioc A m, (1 / (2 * (a : ℝ) ^ 2)) *
        ∑ b ∈ (Finset.Ioc (-(a : ℤ)) (a : ℤ)).filter (fun b => Nat.Coprime a b.natAbs),
          F ((b : ℝ) / a)) -
        (3 / Real.pi ^ 2) * Real.log ((m : ℝ) / A) * ∫ s in (-1 : ℝ)..1, F s| ≤
      18 * M + 2 * V := by
  let I : ℝ := ∫ s in (-1 : ℝ)..1, F s
  let g : ℝ → ℝ := fun s => F s - I / 2
  have hI_nonneg : 0 ≤ I := by
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro s hs
    exact (hbound s hs).1
  have hI_le : I ≤ 2 * M := by
    have hconst : ∫ _s in (-1 : ℝ)..1, M = 2 * M := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [← hconst]
    apply intervalIntegral.integral_mono_on (by norm_num) hint intervalIntegrable_const
    intro s hs
    exact (hbound s hs).2
  have hI_abs : |I| ≤ 2 * M := by
    rw [abs_of_nonneg hI_nonneg]
    exact hI_le
  have hdiff_eq :
      (∑ a ∈ Finset.Ioc A m, (1 / (2 * (a : ℝ) ^ 2)) *
          ∑ b ∈ (Finset.Ioc (-(a : ℤ)) (a : ℤ)).filter (fun b => Nat.Coprime a b.natAbs),
            F ((b : ℝ) / a)) -
        (I / 2) * ∑ a ∈ Finset.Ioc A m, (Nat.totient a : ℝ) / (a : ℝ) ^ 2 =
      ∑ a ∈ Finset.Ioc A m, (1 / (2 * (a : ℝ) ^ 2)) *
          ∑ b ∈ (Finset.Ioc (-(a : ℤ)) (a : ℤ)).filter (fun b => Nat.Coprime a b.natAbs),
            g ((b : ℝ) / a) := by
    have htot : (I / 2) * ∑ a ∈ Finset.Ioc A m, (Nat.totient a : ℝ) / (a : ℝ) ^ 2 =
        ∑ a ∈ Finset.Ioc A m, (1 / (2 * (a : ℝ) ^ 2)) *
          ∑ _b ∈ (Finset.Ioc (-(a : ℤ)) (a : ℤ)).filter (fun b => Nat.Coprime a b.natAbs),
            (I / 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha1 : 1 ≤ a := by
        have := (Finset.mem_Ioc.mp ha).1
        omega
      rw [Finset.sum_const, nsmul_eq_mul, card_Ioc_coprime a ha1, Nat.cast_mul]
      have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [ha0]
      ring
    rw [htot, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
  have hmain :
      |(I / 2) * (∑ a ∈ Finset.Ioc A m, (Nat.totient a : ℝ) / (a : ℝ) ^ 2) -
          (3 / Real.pi ^ 2) * Real.log ((m : ℝ) / A) * I| ≤ 18 * M := by
    have heq : (I / 2) * (∑ a ∈ Finset.Ioc A m, (Nat.totient a : ℝ) / (a : ℝ) ^ 2) -
          (3 / Real.pi ^ 2) * Real.log ((m : ℝ) / A) * I =
        (I / 2) * ((∑ a ∈ Finset.Ioc A m, (Nat.totient a : ℝ) / (a : ℝ) ^ 2) -
          (6 / Real.pi ^ 2) * Real.log ((m : ℝ) / A)) := by ring
    rw [heq, abs_mul, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ ≤ (2 * M / 2) * 18 :=
        mul_le_mul (div_le_div_of_nonneg_right hI_abs (by norm_num))
          (totient_Ioc_error_le_eighteen hA hAm) (abs_nonneg _) (by positivity)
      _ = 18 * M := by ring
  have hrem :
      |∑ a ∈ Finset.Ioc A m, (1 / (2 * (a : ℝ) ^ 2)) *
          ∑ b ∈ (Finset.Ioc (-(a : ℤ)) (a : ℤ)).filter (fun b => Nat.Coprime a b.natAbs),
            g ((b : ℝ) / a)| ≤ 2 * V := by
    rw [mobius_coprime_slope_expansion g hA hAm]
    calc
      _ ≤ ∑ d ∈ Finset.Icc 1 m, |(moebius d : ℝ) / (2 * (d : ℝ) ^ 2)| *
          |∑ k ∈ Finset.Ioc (A / d) (m / d), (1 / (k : ℝ) ^ 2) *
            ∑ l ∈ Finset.Ioc (-(k : ℤ)) (k : ℤ), g ((l : ℝ) / k)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine Finset.sum_le_sum fun d _ => ?_
        rw [abs_mul]
      _ ≤ ∑ d ∈ Finset.Icc 1 m, (1 / (2 * (d : ℝ) ^ 2)) * (2 * V) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hmu : |(moebius d : ℝ) / (2 * (d : ℝ) ^ 2)| ≤ 1 / (2 * (d : ℝ) ^ 2) := by
          rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ 2 * (d : ℝ) ^ 2 by positivity)]
          exact div_le_div_of_nonneg_right (abs_moebius_le_one_real d) (by positivity)
        have hinner : |∑ k ∈ Finset.Ioc (A / d) (m / d), (1 / (k : ℝ) ^ 2) *
            ∑ l ∈ Finset.Ioc (-(k : ℤ)) (k : ℤ), g ((l : ℝ) / k)| ≤ 2 * V := by
          calc
            _ ≤ ∑ k ∈ Finset.Ioc (A / d) (m / d), |(1 / (k : ℝ) ^ 2) *
                ∑ l ∈ Finset.Ioc (-(k : ℤ)) (k : ℤ), g ((l : ℝ) / k)| :=
              Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ k ∈ Finset.Icc 1 m, V / (k : ℝ) ^ 2 := by
              have hsub : Finset.Ioc (A / d) (m / d) ⊆ Finset.Icc 1 m := by
                intro k hk
                rw [Finset.mem_Ioc] at hk
                rw [Finset.mem_Icc]
                exact ⟨Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hk.1),
                  hk.2.trans (Nat.div_le_self m d)⟩
              refine (Finset.sum_le_sum fun k hk => ?_).trans
                (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
              have hk1 : 1 ≤ k := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hk).1)
              have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
              have hcard : (Finset.Ioc (-(k : ℤ)) (k : ℤ)).card = 2 * k := by
                rw [Int.card_Ioc]
                omega
              have hgsum : ∑ l ∈ Finset.Ioc (-(k : ℤ)) (k : ℤ), g ((l : ℝ) / k) =
                  (∑ l ∈ Finset.Ioc (-(k : ℤ)) (k : ℤ), F ((l : ℝ) / k)) - (k : ℝ) * I := by
                simp only [g, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
                push_cast
                ring
              have hg_bound : |(1 / (k : ℝ) ^ 2) *
                  ∑ l ∈ Finset.Ioc (-(k : ℤ)) (k : ℤ), g ((l : ℝ) / k)| ≤ V / (k : ℝ) ^ 2 := by
                have hriem := riemann_sum_tv_bound F V hV htv hint k hk1
                have heq' : (1 / (k : ℝ) ^ 2) *
                    ∑ l ∈ Finset.Ioc (-(k : ℤ)) (k : ℤ), g ((l : ℝ) / k) =
                    (1 / (k : ℝ)) * ((1 / (k : ℝ)) *
                      ∑ l ∈ Finset.Ioc (-(k : ℤ)) (k : ℤ), F ((l : ℝ) / k) - I) := by
                  rw [hgsum]
                  field_simp [hkpos.ne']
                rw [heq', abs_mul, abs_of_nonneg (by positivity)]
                calc
                  _ ≤ (1 / (k : ℝ)) * (V / k) :=
                    mul_le_mul_of_nonneg_left hriem (by positivity)
                  _ = V / (k : ℝ) ^ 2 := by ring
              exact hg_bound
            _ = V * ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => by ring
            _ ≤ V * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_le_two m) hV
            _ = 2 * V := by ring
        exact mul_le_mul hmu hinner (abs_nonneg _) (by positivity)
      _ = V * ∑ d ∈ Finset.Icc 1 m, (1 : ℝ) / (d : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => by ring
      _ ≤ V * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_le_two m) hV
      _ = 2 * V := by ring
  have htri :
      (∑ a ∈ Finset.Ioc A m, (1 / (2 * (a : ℝ) ^ 2)) *
          ∑ b ∈ (Finset.Ioc (-(a : ℤ)) (a : ℤ)).filter (fun b => Nat.Coprime a b.natAbs),
            F ((b : ℝ) / a)) -
        (3 / Real.pi ^ 2) * Real.log ((m : ℝ) / A) * I =
      (∑ a ∈ Finset.Ioc A m, (1 / (2 * (a : ℝ) ^ 2)) *
          ∑ b ∈ (Finset.Ioc (-(a : ℤ)) (a : ℤ)).filter (fun b => Nat.Coprime a b.natAbs),
            g ((b : ℝ) / a)) +
        ((I / 2) * ∑ a ∈ Finset.Ioc A m, (Nat.totient a : ℝ) / (a : ℝ) ^ 2 -
          (3 / Real.pi ^ 2) * Real.log ((m : ℝ) / A) * I) := by
    linarith [hdiff_eq]
  change |(_ : ℝ) - _ * I| ≤ _
  rw [htri]
  exact (abs_add_le _ _).trans ((add_le_add hrem hmain).trans_eq (add_comm _ _))

end CoprimeSlopeEquidistribution

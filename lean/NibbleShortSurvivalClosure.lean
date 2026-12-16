import NibbleCertifiedLineLoad
import NibbleConcreteG1G2G3G4Defs

/-! Constant positive lower bound on `shortSurvival` for `certifiedSchedule cutoff0 eta0 n`:
For all sufficiently large `n`, every `d ∈ shortDirections cutoff0` has
`load (certifiedPlan cutoff0 eta0 n) v d t ≤ 2 - 2 * (1 / 1000)`,
which by `NibblePlanBounds.subdividedSchedule_shortSurvival_lower` gives
a positive constant lower bound on `(certifiedSchedule cutoff0 eta0 n).shortSurvival t v`. -/

open GridLineSupports NibbleClockWeights NibblePlanBounds NibbleRectanglePlan
open CertificateLeafCover CertificateLeafPartition CertificateRectangleSchedule CertificateScheduleSetup
open NibbleCertifiedLineLoad NibbleMedDirectionBudget NibbleConcreteG1G2G3G4Defs
open PrimitiveLineDivisors RawNibbleProcess
open Filter
open scoped BigOperators Classical

namespace NibbleShortSurvivalClosure

noncomputable def cShortGap : ℝ := 1 / 1000

theorem cShortGap_pos : 0 < cShortGap := by norm_num [cShortGap]

theorem cShortGap_le_one : cShortGap ≤ 1 := by norm_num [cShortGap]

private theorem sum_le_of_nodup_at_most_one {α : Type*} (l : List α) (hf : l.Nodup)
    (good : α → Prop) [DecidablePred good] (weight : α → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hcap : ∀ p ∈ l, good p → weight p ≤ B)
    (huniq : ∀ p ∈ l, ∀ q ∈ l, good p → good q → p = q) :
    (l.map (fun p => if good p then weight p else 0)).sum ≤ B := by
  induction l with
  | nil => simpa using hB
  | cons p tail ih =>
    rw [List.nodup_cons] at hf
    simp only [List.map_cons, List.sum_cons]
    by_cases hp : good p
    · have hzero : (tail.map (fun a => if good a then weight a else 0)) = tail.map fun _ => (0 : ℝ) :=
        List.map_congr_left fun q hq => ite_eq_right (fun hq' =>
          hf.1 ((huniq p List.mem_cons_self q (List.mem_cons_of_mem _ hq) hp hq').symm ▸ hq))
      simpa [hp, hzero] using hcap p List.mem_cons_self hp
    · simp only [ite_eq_right hp, zero_add]
      exact ih hf.2 (fun q hq hqg => hcap q (List.mem_cons_of_mem _ hq) hqg)
        (fun q hq r hr => huniq q (List.mem_cons_of_mem _ hq) r (List.mem_cons_of_mem _ hr))

private theorem nat_div_eq_of_frac_mem {k x n : ℕ} (hn : 0 < n)
    (hlo : (k : ℝ) / 96 ≤ (x : ℝ) / (n : ℝ))
    (hhi : (x : ℝ) / (n : ℝ) < ((k : ℝ) + 1) / 96) :
    (96 * x) / n = k := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1 : (k : ℝ) * (n : ℝ) ≤ 96 * (x : ℝ) := by
    have := (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 96) hnR).mp hlo
    linarith
  have h2 : 96 * (x : ℝ) < ((k : ℝ) + 1) * (n : ℝ) := by
    have := (div_lt_div_iff₀ hnR (by norm_num : (0 : ℝ) < 96)).mp hhi
    linarith
  have h1N : k * n ≤ 96 * x := by exact_mod_cast h1
  have h2N : 96 * x < (k + 1) * n := by exact_mod_cast h2
  have hge : k ≤ (96 * x) / n := (Nat.le_div_iff_mul_le hn).mpr (by simpa only [Nat.mul_comm] using h1N)
  have hlt : (96 * x) / n < k + 1 := (Nat.div_lt_iff_lt_mul hn).mpr (by simpa only [Nat.mul_comm] using h2N)
  omega

/-- Exact point-wise load upper bound from `StaticDensityCertificate.entry` at cell
`((96 * x.1.toNat) / n, (96 * x.2.toNat) / n)`. -/
theorem certifiedPlan_point_cell_load_le {n t : ℕ} (hn : 0 < n) {x : Point}
    (hx : x ∈ RawNibbleTarget.grid n) :
    (∑ j ∈ Finset.range t,
      if x ∈ (certifiedPlan cutoff0 eta0 n).rectangle j
      then (certifiedPlan cutoff0 eta0 n).increment j else 0) ≤
      (StaticDensityCertificate.entry ((96 * x.1.toNat) / n) ((96 * x.2.toNat) / n) : ℝ) / 1000 := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  obtain ⟨hx0, hx1, hy0, hy1⟩ := (RawNibbleTarget.mem_grid_iff n x).mp hx
  have hcoords := actual_piece_partition
    (div_nonneg (show 0 ≤ (x.1 : ℝ) by exact_mod_cast hx0) hnR.le)
    ((div_lt_one hnR).mpr (by exact_mod_cast hx1))
    (div_nonneg (show 0 ≤ (x.2 : ℝ) by exact_mod_cast hy0) hnR.le)
    ((div_lt_one hnR).mpr (by exact_mod_cast hy1))
  obtain ⟨p, ⟨hp_mem, hp_reg⟩, hp_uniq⟩ := hcoords
  have hp_box : (p.col : ℝ) / 96 ≤ (x.1 : ℝ) / n ∧ (x.1 : ℝ) / n < ((p.col : ℝ) + 1) / 96 ∧
      (p.row : ℝ) / 96 ≤ (x.2 : ℝ) / n ∧ (x.2 : ℝ) / n < ((p.row : ℝ) + 1) / 96 := by
    simp only [region, rectangle, Set.mem_prod, Set.mem_Ico, clippedLeft, clippedRight,
      Rat.cast_max, Rat.cast_min, Rat.cast_div, Rat.cast_natCast, Rat.cast_add, Rat.cast_ofNat,
      Rat.cast_one, max_le_iff, lt_min_iff] at hp_reg
    exact ⟨hp_reg.1.1.2, hp_reg.1.2.2, hp_reg.2.1.2, hp_reg.2.2.2⟩
  have hx1_eq : (x.1.toNat : ℝ) = (x.1 : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hx0
  have hx2_eq : (x.2.toNat : ℝ) = (x.2 : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hy0
  have hcol : (96 * x.1.toNat) / n = p.col := by
    refine nat_div_eq_of_frac_mem hn ?_ ?_
    · rw [hx1_eq]; exact hp_box.1
    · rw [hx1_eq]; exact hp_box.2.1
  have hrow : (96 * x.2.toNat) / n = p.row := by
    refine nat_div_eq_of_frac_mem hn ?_ ?_
    · rw [hx2_eq]; exact hp_box.2.2.1
    · rw [hx2_eq]; exact hp_box.2.2.2
  rw [hcol, hrow]
  refine (subdividedPlan_point_load_le _ cutoff0 eta0 n t x hn
    (latticeStages_density_nonneg _ n (stages_density_nonneg fullLeaves))).trans ?_
  simp only [stages, List.map_map, Function.comp_def]
  have hsum_le :
      (List.map (fun r => if x ∈ (latticeStage n (rectangle r)).rectangle
        then (latticeStage n (rectangle r)).density else 0) (orderedPieces fullLeaves)).sum ≤
      (rectangle p).density := by
    refine sum_le_of_nodup_at_most_one _ orderedPieces_full_nodup _ _ _
      (by unfold rectangle StaticDensityCertificate.density; positivity)
      (fun r hr hvr => ?_)
      (fun r hr s hs hvr hvs =>
        (hp_uniq r ⟨hr, ((mem_latticeStage n (rectangle r) x).mp hvr).2⟩).trans
          (hp_uniq s ⟨hs, ((mem_latticeStage n (rectangle s) x).mp hvs).2⟩).symm)
    have hrp : r = p := hp_uniq r ⟨hr, ((mem_latticeStage n (rectangle r) x).mp hvr).2⟩
    subst hrp
    exact le_rfl
  exact hsum_le.trans_eq (by unfold rectangle StaticDensityCertificate.density; push_cast; rfl)

private theorem card_mul_le_of_bounds {S : Finset ℤ} {c L R : ℤ} (hc : 0 < c)
    (hLR : L ≤ R) (hS : ∀ x ∈ S, L ≤ c * x ∧ c * x < R) :
    (S.card : ℝ) * (c : ℝ) ≤ (R - L : ℝ) + (c : ℝ) - 1 := by
  by_cases hne : S.Nonempty
  · let a := S.min' hne
    let b := S.max' hne
    have ha := hS a (S.min'_mem hne)
    have hb := hS b (S.max'_mem hne)
    have hsub : S ⊆ Finset.Icc a b := fun x hx =>
      Finset.mem_Icc.mpr ⟨S.min'_le x hx, S.le_max' x hx⟩
    have hcard : (S.card : ℤ) ≤ b - a + 1 := by
      have h1 : S.card ≤ (Finset.Icc a b).card := Finset.card_le_card hsub
      have h2 : a ≤ b := S.min'_le b (S.max'_mem hne)
      rw [Int.card_Icc] at h1
      omega
    have hmul : (S.card : ℤ) * c ≤ (R - L) + c - 1 := by
      nlinarith
    exact_mod_cast hmul
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero, zero_mul]
    have hc1 : (1 : ℤ) ≤ c := hc
    have h1 : (0 : ℤ) ≤ (R - L) + c - 1 := by omega
    exact_mod_cast h1

theorem load_eq_sum_point_load_div (plan : Plan) (v d : Point) (t : ℕ) :
    load plan v d t =
      (∑ x ∈ lineVertices plan.grid v d,
        ∑ j ∈ Finset.range t, if x ∈ plan.rectangle j then plan.increment j else 0) /
        (plan.side : ℝ) := by
  unfold load
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  congr 1
  have hswap :
      (∑ j ∈ Finset.range t, plan.increment j *
          ((lineVertices (plan.grid ∩ plan.rectangle j) v d).card : ℝ)) =
      ∑ j ∈ Finset.range t, ∑ x ∈ lineVertices plan.grid v d,
        if x ∈ plan.rectangle j then plan.increment j else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsub : lineVertices (plan.grid ∩ plan.rectangle j) v d =
        lineVertices plan.grid v d ∩ plan.rectangle j := by
      ext x
      simp only [lineVertices, Finset.mem_filter, Finset.mem_inter]
      tauto
    rw [Finset.sum_ite_mem, ← hsub, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hswap, Finset.sum_comm]

theorem certifiedPlan_load_le_gap_of_ge_three {n t : ℕ} (v d : Point)
    (hprim : Int.gcd d.1 d.2 = 1) (hd3 : 3 ≤ directionSize d) (hdn : directionSize d ≤ n) :
    load (certifiedPlan cutoff0 eta0 n) v d t ≤ 2 - 2 * cShortGap := by
  have h := certifiedPlan_line_load_le cutoff0 eta0 n t v d hprim (by omega) hdn
  have hd3R : (3 : ℝ) ≤ (directionSize d : ℝ) := by exact_mod_cast hd3
  have h1 : 2 * ((1459 : ℝ) / 500) / (directionSize d : ℝ) ≤ 2 * ((1459 : ℝ) / 500) / 3 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd3R
  have h2 : 2 * ((1459 : ℝ) / 500) / 3 ≤ 2 - 2 * cShortGap := by
    norm_num [cShortGap]
  exact h.trans (h1.trans h2)

private theorem two_dvd_and_odd_of_gcd {a b : ℤ} (ha : a.natAbs = 2) (hg : Int.gcd a b = 1) :
    (2 : ℤ) ∣ a ∧ b % 2 = 1 := by
  have ha2 : (2 : ℤ) ∣ a := by
    have : (2 : ℕ) ∣ a.natAbs := by rw [ha]
    exact Int.natCast_dvd.mpr this
  have hb_odd : b % 2 = 1 := by
    by_contra hb
    have hb2 : (2 : ℕ) ∣ b.natAbs := by
      have : (2 : ℤ) ∣ b := by omega
      exact Int.natCast_dvd.mp this
    have hdvd : (2 : ℕ) ∣ Int.gcd a b := Nat.dvd_gcd (by rw [ha]) hb2
    rw [hg] at hdvd
    omega
  exact ⟨ha2, hb_odd⟩

private theorem even_of_mul_eq_two_mul {a b x y : ℤ} (ha : a.natAbs = 2) (hg : Int.gcd a b = 1)
    (hxy : b * x = a * y) : x % 2 = 0 := by
  obtain ⟨⟨k, hk⟩, hb⟩ := two_dvd_and_odd_of_gcd ha hg
  have h1 : (b * x) % 2 = 0 := by
    rw [hxy, hk, mul_assoc]
    simp
  have h2 := Int.mul_emod b x 2
  rw [hb, one_mul, Int.emod_emod] at h2
  omega

theorem certifiedPlan_load_le_gap_of_two {n t : ℕ} (hn : 100 ≤ n) (v d : Point)
    (hprim : Int.gcd d.1 d.2 = 1) (hd2 : directionSize d = 2) :
    load (certifiedPlan cutoff0 eta0 n) v d t ≤ 2 - 2 * cShortGap := by
  have hn_pos : 0 < n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hcard : ((lineVertices (RawNibbleTarget.grid n) v d).card : ℝ) ≤ (n : ℝ) / 2 + 1 := by
    let S := (lineVertices (RawNibbleTarget.grid n) v d).image
      (fun w => if d.1.natAbs = 2 then w.1 else w.2)
    have hinj : ∀ w1 ∈ lineVertices (RawNibbleTarget.grid n) v d,
        ∀ w2 ∈ lineVertices (RawNibbleTarget.grid n) v d,
        (if d.1.natAbs = 2 then w1.1 else w1.2) =
          (if d.1.natAbs = 2 then w2.1 else w2.2) → w1 = w2 := by
      intro w1 hw1 w2 hw2 heq
      have h1 := (Finset.mem_filter.mp hw1).2
      have h2 := (Finset.mem_filter.mp hw2).2
      unfold detFromLine at h1 h2
      split_ifs at heq with hd1
      · have hd1_ne : d.1 ≠ 0 := by omega
        have hdet : d.1 * (w1.2 - w2.2) = 0 := by linear_combination h1 - h2 + d.2 * heq
        have hy : w1.2 = w2.2 := sub_eq_zero.mp ((mul_eq_zero.mp hdet).resolve_left hd1_ne)
        exact Prod.ext heq hy
      · have hd2_abs : d.2.natAbs = 2 := by unfold directionSize at hd2; omega
        have hd2_ne : d.2 ≠ 0 := by omega
        have hdet : d.2 * (w1.1 - w2.1) = 0 := by linear_combination -(h1 - h2) + d.1 * heq
        have hx : w1.1 = w2.1 := sub_eq_zero.mp ((mul_eq_zero.mp hdet).resolve_left hd2_ne)
        exact Prod.ext hx heq
    have hcard_eq : (lineVertices (RawNibbleTarget.grid n) v d).card = S.card :=
      (Finset.card_image_of_injOn fun w1 hw1 w2 hw2 heq => hinj w1 hw1 w2 hw2 heq).symm
    let c0 : ℤ := if d.1.natAbs = 2 then v.1 else v.2
    let T := S.image (fun z => (z - c0) / 2)
    have hT_inj : Set.InjOn (fun z => (z - c0) / 2) (S : Set ℤ) := by
      intro z1 hz1 z2 hz2 heq
      rcases Finset.mem_image.mp hz1 with ⟨w1, hw1, rfl⟩
      rcases Finset.mem_image.mp hz2 with ⟨w2, hw2, rfl⟩
      have h1 := (Finset.mem_filter.mp hw1).2
      have h2 := (Finset.mem_filter.mp hw2).2
      unfold detFromLine at h1 h2
      split_ifs at heq ⊢ with hd1
      · have hw1_mod := even_of_mul_eq_two_mul hd1 hprim
          (show d.2 * (w1.1 - v.1) = d.1 * (w1.2 - v.2) by linear_combination -h1)
        have hw2_mod := even_of_mul_eq_two_mul hd1 hprim
          (show d.2 * (w2.1 - v.1) = d.1 * (w2.2 - v.2) by linear_combination -h2)
        dsimp only [c0] at heq
        simp only [hd1, ↓reduceIte] at heq
        omega
      · have hd2_abs : d.2.natAbs = 2 := by unfold directionSize at hd2; omega
        have hprim' : Int.gcd d.2 d.1 = 1 := by simpa only [Int.gcd_comm] using hprim
        have hw1_mod := even_of_mul_eq_two_mul hd2_abs hprim'
          (show d.1 * (w1.2 - v.2) = d.2 * (w1.1 - v.1) by linear_combination h1)
        have hw2_mod := even_of_mul_eq_two_mul hd2_abs hprim'
          (show d.1 * (w2.2 - v.2) = d.2 * (w2.1 - v.1) by linear_combination h2)
        dsimp only [c0] at heq
        simp only [hd1, ↓reduceIte] at heq
        omega
    have hT_card : S.card = T.card := (Finset.card_image_of_injOn hT_inj).symm
    have hT_bounds : ∀ k ∈ T, (-c0 : ℤ) ≤ 2 * k ∧ 2 * k < (n : ℤ) - c0 := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨z, hz, rfl⟩
      rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
      have hw_grid := (RawNibbleTarget.mem_grid_iff n w).mp (Finset.mem_filter.mp hw).1
      unfold GridDensityTarget.inIntGrid at hw_grid
      have h1 := (Finset.mem_filter.mp hw).2
      unfold detFromLine at h1
      split_ifs with hd1
      · have hw_mod := even_of_mul_eq_two_mul hd1 hprim
          (show d.2 * (w.1 - v.1) = d.1 * (w.2 - v.2) by linear_combination -h1)
        have hdiv : 2 * ((w.1 - v.1) / 2) = w.1 - v.1 := by omega
        dsimp only [c0]
        simp only [hd1, ↓reduceIte, hdiv]
        omega
      · have hd2_abs : d.2.natAbs = 2 := by unfold directionSize at hd2; omega
        have hprim' : Int.gcd d.2 d.1 = 1 := by simpa only [Int.gcd_comm] using hprim
        have hw_mod := even_of_mul_eq_two_mul hd2_abs hprim'
          (show d.1 * (w.2 - v.2) = d.2 * (w.1 - v.1) by linear_combination h1)
        have hdiv : 2 * ((w.2 - v.2) / 2) = w.2 - v.2 := by omega
        dsimp only [c0]
        simp only [hd1, ↓reduceIte, hdiv]
        omega
    have hmul := card_mul_le_of_bounds (by norm_num : (0 : ℤ) < 2) (by omega : (-c0 : ℤ) ≤ (n : ℤ) - c0) hT_bounds
    rw [hcard_eq, hT_card]
    push_cast at hmul ⊢
    linarith
  have hload : load (certifiedPlan cutoff0 eta0 n) v d t ≤
      ((lineVertices (RawNibbleTarget.grid n) v d).card : ℝ) * ((1459 : ℝ) / 500) / (n : ℝ) := by
    rw [load_eq_sum_point_load_div]
    have hgrid : (certifiedPlan cutoff0 eta0 n).grid = RawNibbleTarget.grid n := rfl
    have hside : (certifiedPlan cutoff0 eta0 n).side = n := rfl
    rw [hgrid, hside]
    refine div_le_div_of_nonneg_right ?_ hnR.le
    calc
      (∑ x ∈ lineVertices (RawNibbleTarget.grid n) v d,
          ∑ j ∈ Finset.range t, (if x ∈ (certifiedPlan cutoff0 eta0 n).rectangle j
            then (certifiedPlan cutoff0 eta0 n).increment j else 0))
          ≤ ∑ _x ∈ lineVertices (RawNibbleTarget.grid n) v d, ((1459 : ℝ) / 500) := by
            refine Finset.sum_le_sum fun x hx => ?_
            exact certifiedPlan_point_load_le cutoff0 eta0 n t hn_pos x (Finset.mem_filter.mp hx).1
      _ = ((lineVertices (RawNibbleTarget.grid n) v d).card : ℝ) * ((1459 : ℝ) / 500) := by
            rw [Finset.sum_const, nsmul_eq_mul]
  have hbound : ((lineVertices (RawNibbleTarget.grid n) v d).card : ℝ) * ((1459 : ℝ) / 500) / (n : ℝ) ≤
      ((n : ℝ) / 2 + 1) * ((1459 : ℝ) / 500) / (n : ℝ) := by
    gcongr
  have hfinal : ((n : ℝ) / 2 + 1) * ((1459 : ℝ) / 500) / (n : ℝ) ≤ 2 - 2 * cShortGap := by
    have hn100 : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [div_le_iff₀ hnR]
    unfold cShortGap
    nlinarith
  exact hload.trans (hbound.trans hfinal)

private theorem load_le_of_axis_line {n t : ℕ} (hn : 20000 ≤ n) (v : Point) (horiz : Bool) :
    load (certifiedPlan cutoff0 eta0 n) v (if horiz then (1, 0) else (0, 1)) t ≤ 2 - 2 * cShortGap := by
  have hn_pos : 0 < n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  let d := if horiz then ((1, 0) : Point) else (0, 1)
  by_cases hv : (if horiz then v.2 else v.1) ∈ Finset.Ico (0 : ℤ) n
  · have hv0 : 0 ≤ (if horiz then v.2 else v.1) := (Finset.mem_Ico.mp hv).1
    have hv1 : (if horiz then v.2 else v.1) < n := (Finset.mem_Ico.mp hv).2
    let j0 : ℕ := (96 * (if horiz then v.2 else v.1).toNat) / n
    have hj0 : j0 < 96 := by
      dsimp [j0]
      rw [Nat.div_lt_iff_lt_mul hn_pos]
      have : (if horiz then v.2 else v.1).toNat < n := by omega
      nlinarith
    have hload : load (certifiedPlan cutoff0 eta0 n) v d t ≤
        (∑ x ∈ lineVertices (RawNibbleTarget.grid n) v d,
          (StaticDensityCertificate.entry ((96 * x.1.toNat) / n) ((96 * x.2.toNat) / n) : ℝ) / 1000) /
          (n : ℝ) := by
      rw [load_eq_sum_point_load_div]
      have hgrid : (certifiedPlan cutoff0 eta0 n).grid = RawNibbleTarget.grid n := rfl
      have hside : (certifiedPlan cutoff0 eta0 n).side = n := rfl
      rw [hgrid, hside]
      refine div_le_div_of_nonneg_right ?_ hnR.le
      refine Finset.sum_le_sum fun x hx => ?_
      exact certifiedPlan_point_cell_load_le hn_pos (Finset.mem_filter.mp hx).1
    -- Every x on the line has fixed coordinate = j0, and variable coordinate in range 96
    let varCoord (x : Point) : ℤ := if horiz then x.1 else x.2
    let varCell (x : Point) : ℕ := (96 * (varCoord x).toNat) / n
    have hmap : ∀ x ∈ lineVertices (RawNibbleTarget.grid n) v d, varCell x ∈ Finset.range 96 := by
      intro x hx
      have hxg := (RawNibbleTarget.mem_grid_iff n x).mp (Finset.mem_filter.mp hx).1
      unfold GridDensityTarget.inIntGrid at hxg
      dsimp only [varCell, varCoord]
      rw [Finset.mem_range, Nat.div_lt_iff_lt_mul hn_pos]
      split_ifs <;> omega
    have hcell_eq : ∀ x ∈ lineVertices (RawNibbleTarget.grid n) v d,
        StaticDensityCertificate.entry ((96 * x.1.toNat) / n) ((96 * x.2.toNat) / n) =
          StaticDensityCertificate.entry (varCell x) j0 := by
      intro x hx
      have hdet := (Finset.mem_filter.mp hx).2
      unfold detFromLine at hdet
      cases horiz
      · simp only [Bool.false_eq_true, ↓reduceIte, d] at hdet ⊢
        have hx1 : x.1 = v.1 := by linear_combination -hdet
        have hxg := (RawNibbleTarget.mem_grid_iff n x).mp (Finset.mem_filter.mp hx).1
        unfold GridDensityTarget.inIntGrid at hxg
        dsimp only [varCell, varCoord, j0]
        simp only [Bool.false_eq_true, ↓reduceIte, hx1]
        exact StaticDensityCertificate.symmetric
          (hi := by rw [Nat.div_lt_iff_lt_mul hn_pos]; omega)
          (hj := by rw [Nat.div_lt_iff_lt_mul hn_pos]; omega)
      · simp only [↓reduceIte, d] at hdet ⊢
        have hx2 : x.2 = v.2 := by linear_combination hdet
        dsimp only [varCell, varCoord, j0]
        simp only [↓reduceIte, hx2]
    have hsum_cells :
        (∑ x ∈ lineVertices (RawNibbleTarget.grid n) v d,
          (StaticDensityCertificate.entry ((96 * x.1.toNat) / n) ((96 * x.2.toNat) / n) : ℝ) / 1000) ≤
        ∑ i ∈ Finset.range 96, (((n : ℝ) + 95) / 96) *
          ((StaticDensityCertificate.entry i j0 : ℝ) / 1000) := by
      rw [← Finset.sum_fiberwise_of_maps_to hmap
        (fun x => (StaticDensityCertificate.entry ((96 * x.1.toNat) / n) ((96 * x.2.toNat) / n) : ℝ) / 1000)]
      refine Finset.sum_le_sum fun i _ => ?_
      let F := (lineVertices (RawNibbleTarget.grid n) v d).filter (fun x => varCell x = i)
      have hF_eq : ∑ x ∈ F, (StaticDensityCertificate.entry ((96 * x.1.toNat) / n) ((96 * x.2.toNat) / n) : ℝ) / 1000 =
          (F.card : ℝ) * ((StaticDensityCertificate.entry i j0 : ℝ) / 1000) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun x hx => ?_
        rcases Finset.mem_filter.mp hx with ⟨hxL, hxi⟩
        rw [hcell_eq x hxL, hxi]
      rw [hF_eq]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      let S := F.image varCoord
      have hinj : Set.InjOn varCoord (F : Set Point) := by
        intro x1 hx1 x2 hx2 heq
        have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx1).1).2
        have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx2).1).2
        unfold detFromLine at h1 h2
        cases horiz <;> simp only [Bool.false_eq_true, ↓reduceIte, d, varCoord] at h1 h2 heq
        · have : x1.1 = x2.1 := by linear_combination -(h1 - h2)
          exact Prod.ext this heq
        · have : x1.2 = x2.2 := by linear_combination h1 - h2
          exact Prod.ext heq this
      have hF_card : F.card = S.card := (Finset.card_image_of_injOn hinj).symm
      have hS_bounds : ∀ z ∈ S, (i : ℤ) * n ≤ 96 * z ∧ 96 * z < ((i : ℤ) + 1) * n := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
        rcases Finset.mem_filter.mp hx with ⟨hxL, hxi⟩
        have hxg := (RawNibbleTarget.mem_grid_iff n x).mp (Finset.mem_filter.mp hxL).1
        unfold GridDensityTarget.inIntGrid at hxg
        have hz0 : 0 ≤ varCoord x := by cases horiz <;> simp [varCoord] <;> omega
        have hz_eq : ((varCoord x).toNat : ℤ) = varCoord x := Int.toNat_of_nonneg hz0
        have hdiv : (96 * (varCoord x).toNat) / n = i := hxi
        have hloN : i * n ≤ 96 * (varCoord x).toNat := by
          rw [← hdiv]
          simpa only [Nat.mul_comm] using Nat.div_mul_le_self (96 * (varCoord x).toNat) n
        have hhiN : 96 * (varCoord x).toNat < (i + 1) * n := by
          exact (Nat.div_lt_iff_lt_mul hn_pos).mp (by rw [hdiv]; exact Nat.lt_succ_self i)
        have hloZ : (i : ℤ) * n ≤ 96 * varCoord x := by
          rw [← hz_eq]
          exact_mod_cast hloN
        have hhiZ : 96 * varCoord x < ((i : ℤ) + 1) * n := by
          rw [← hz_eq]
          exact_mod_cast hhiN
        exact ⟨hloZ, hhiZ⟩
      have hmul := card_mul_le_of_bounds (by norm_num : (0 : ℤ) < 96)
        (by nlinarith : (i : ℤ) * n ≤ ((i : ℤ) + 1) * n) hS_bounds
      rw [hF_card]
      push_cast at hmul
      linarith
    have hcol_le : (∑ i ∈ Finset.range 96, (StaticDensityCertificate.entry i j0 : ℝ)) ≤ 190037 := by
      exact_mod_cast StaticDensityCertificate.column_sum_le hj0
    have hsum_final :
        (∑ i ∈ Finset.range 96, (((n : ℝ) + 95) / 96) *
          ((StaticDensityCertificate.entry i j0 : ℝ) / 1000)) ≤
        ((n : ℝ) + 95) / 96 * (190037 / 1000) := by
      rw [← Finset.mul_sum, ← Finset.sum_div]
      gcongr
    have hdiv_final : (((n : ℝ) + 95) / 96 * (190037 / 1000)) / (n : ℝ) ≤ 2 - 2 * cShortGap := by
      have hn20000 : (20000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [div_le_iff₀ hnR]
      unfold cShortGap
      linarith
    exact hload.trans ((div_le_div_of_nonneg_right (hsum_cells.trans hsum_final) hnR.le).trans hdiv_final)
  · have hempty : lineVertices (RawNibbleTarget.grid n) v d = ∅ := by
      ext x
      simp only [lineVertices, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hxg hdet
      have hg := (RawNibbleTarget.mem_grid_iff n x).mp hxg
      unfold GridDensityTarget.inIntGrid at hg
      unfold detFromLine at hdet
      apply hv
      rw [Finset.mem_Ico]
      cases horiz <;> simp only [Bool.false_eq_true, ↓reduceIte, d] at hdet ⊢
      · have : x.1 = v.1 := by linear_combination -hdet
        omega
      · have : x.2 = v.2 := by linear_combination hdet
        omega
    rw [load_eq_sum_point_load_div]
    have hgrid : (certifiedPlan cutoff0 eta0 n).grid = RawNibbleTarget.grid n := rfl
    rw [hgrid, hempty, Finset.sum_empty, zero_div]
    norm_num [cShortGap]

private theorem diag_fiber_sum_le {n : ℕ} (hn : 0 < n) (M : Finset Point)
    (hM : ∀ x ∈ M, x ∈ RawNibbleTarget.grid n)
    (W : ℝ) (hW : 0 ≤ W) (jFn : ℕ → ℕ)
    (hcard_i : ∀ i ∈ Finset.range 96, ((M.filter (fun x => (96 * x.1.toNat) / n = i)).card : ℝ) ≤ W)
    (hj : ∀ x ∈ M, (96 * x.2.toNat) / n = jFn ((96 * x.1.toNat) / n))
    (hsum_cap : (∑ i ∈ Finset.range 96,
      if (M.filter (fun x => (96 * x.1.toNat) / n = i)).Nonempty
      then (StaticDensityCertificate.entry i (jFn i) : ℝ) else 0) ≤ 166770) :
    (∑ x ∈ M, (StaticDensityCertificate.entry ((96 * x.1.toNat) / n) ((96 * x.2.toNat) / n) : ℝ) / 1000) ≤
      W * (166770 / 1000) := by
  have hmap : ∀ x ∈ M, (96 * x.1.toNat) / n ∈ Finset.range 96 := by
    intro x hx
    have hxg := (RawNibbleTarget.mem_grid_iff n x).mp (hM x hx)
    unfold GridDensityTarget.inIntGrid at hxg
    rw [Finset.mem_range, Nat.div_lt_iff_lt_mul hn]
    omega
  rw [← Finset.sum_div, ← Finset.sum_fiberwise_of_maps_to hmap
    (fun x => (StaticDensityCertificate.entry ((96 * x.1.toNat) / n) ((96 * x.2.toNat) / n) : ℝ))]
  have hstep : (∑ i ∈ Finset.range 96, ∑ x ∈ M.filter (fun x => (96 * x.1.toNat) / n = i),
      (StaticDensityCertificate.entry ((96 * x.1.toNat) / n) ((96 * x.2.toNat) / n) : ℝ)) ≤
      W * 166770 := by
    calc
      _ ≤ ∑ i ∈ Finset.range 96, W *
          (if (M.filter (fun x => (96 * x.1.toNat) / n = i)).Nonempty
           then (StaticDensityCertificate.entry i (jFn i) : ℝ) else 0) := by
        refine Finset.sum_le_sum fun i hi => ?_
        by_cases hne : (M.filter (fun x => (96 * x.1.toNat) / n = i)).Nonempty
        · simp only [hne, ↓reduceIte]
          have hcongr : ∑ x ∈ M.filter (fun x => (96 * x.1.toNat) / n = i),
              (StaticDensityCertificate.entry ((96 * x.1.toNat) / n) ((96 * x.2.toNat) / n) : ℝ) =
              ((M.filter (fun x => (96 * x.1.toNat) / n = i)).card : ℝ) *
                (StaticDensityCertificate.entry i (jFn i) : ℝ) := by
            rw [← nsmul_eq_mul, ← Finset.sum_const]
            refine Finset.sum_congr rfl fun x hx => ?_
            rcases Finset.mem_filter.mp hx with ⟨hxM, hxi⟩
            rw [hj x hxM, hxi]
          rw [hcongr]
          exact mul_le_mul_of_nonneg_right (hcard_i i hi) (Nat.cast_nonneg _)
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
          simp
      _ = W * ∑ i ∈ Finset.range 96,
          (if (M.filter (fun x => (96 * x.1.toNat) / n = i)).Nonempty
           then (StaticDensityCertificate.entry i (jFn i) : ℝ) else 0) := (Finset.mul_sum _ _ _).symm
      _ ≤ W * 166770 := mul_le_mul_of_nonneg_left hsum_cap hW
  exact (div_le_div_of_nonneg_right hstep (by norm_num)).trans_eq (by ring)

private theorem list_range_sum_eq (n : ℕ) (f : ℕ → ℕ) :
    (((List.range n).map f).sum : ℝ) = ∑ i ∈ Finset.range n, (f i : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp [List.range_succ, Finset.sum_range_succ, ih]

private theorem rising_sum_bound (d0 : ℤ) :
    (∑ i ∈ Finset.range 96,
      if 0 ≤ (i : ℤ) + d0 ∧ (i : ℤ) + d0 < 96
      then (StaticDensityCertificate.entry i ((i : ℤ) + d0).toNat : ℝ) else 0) ≤ 166770 := by
  by_cases hd : -95 ≤ d0 ∧ d0 ≤ 95
  · let k : ℕ := (d0 + 95).toNat
    have hk : k < 191 := by omega
    have hle : (∑ i ∈ Finset.range 96,
        if 0 ≤ (i : ℤ) + d0 ∧ (i : ℤ) + d0 < 96
        then (StaticDensityCertificate.entry i ((i : ℤ) + d0).toNat : ℝ) else 0) ≤
        (StaticDensityCertificate.risingSum k : ℝ) := by
      unfold StaticDensityCertificate.risingSum
      rw [list_range_sum_eq]
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs with h1 h2
      · have heq : ((i : ℤ) + d0).toNat = i + k - 95 := by omega
        rw [heq]
      · omega
      · positivity
      · exact le_rfl
    have h1 : (StaticDensityCertificate.risingSum k : ℝ) ≤ 109612 := by
      exact_mod_cast StaticDensityCertificate.rising_sum_le hk
    exact hle.trans (h1.trans (by norm_num))
  · have hzero : (∑ i ∈ Finset.range 96,
        if 0 ≤ (i : ℤ) + d0 ∧ (i : ℤ) + d0 < 96
        then (StaticDensityCertificate.entry i ((i : ℤ) + d0).toNat : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_range] at hi
      exact ite_eq_right (fun _ => by omega)
    rw [hzero]
    norm_num

private theorem falling_sum_bound (s0 : ℤ) :
    (∑ i ∈ Finset.range 96,
      if 0 ≤ s0 - (i : ℤ) ∧ s0 - (i : ℤ) < 96
      then (StaticDensityCertificate.entry i (s0 - (i : ℤ)).toNat : ℝ) else 0) ≤ 166770 := by
  by_cases hs : 0 ≤ s0 ∧ s0 ≤ 190
  · let k : ℕ := s0.toNat
    have hk : k < 191 := by omega
    have hle : (∑ i ∈ Finset.range 96,
        if 0 ≤ s0 - (i : ℤ) ∧ s0 - (i : ℤ) < 96
        then (StaticDensityCertificate.entry i (s0 - (i : ℤ)).toNat : ℝ) else 0) ≤
        (StaticDensityCertificate.fallingSum k : ℝ) := by
      unfold StaticDensityCertificate.fallingSum
      rw [list_range_sum_eq]
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs with h1 h2
      · have heq : (s0 - (i : ℤ)).toNat = k - i := by omega
        rw [heq]
      · omega
      · positivity
      · exact le_rfl
    have h1 : (StaticDensityCertificate.fallingSum k : ℝ) ≤ 166770 := by
      exact_mod_cast StaticDensityCertificate.falling_sum_le hk
    exact hle.trans h1
  · have hzero : (∑ i ∈ Finset.range 96,
        if 0 ≤ s0 - (i : ℤ) ∧ s0 - (i : ℤ) < 96
        then (StaticDensityCertificate.entry i (s0 - (i : ℤ)).toNat : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_range] at hi
      exact ite_eq_right (fun _ => by omega)
    rw [hzero]
    norm_num

private theorem diag_card_sub {n : ℕ} (L : Finset Point)
    (hinj : Set.InjOn Prod.fst (L : Set Point))
    (M : Finset Point) (hM : M ⊆ L) (i : ℕ) (L_sub R_sub : ℤ) (hLR : L_sub ≤ R_sub)
    (hbounds : ∀ x ∈ M.filter (fun x => (96 * x.1.toNat) / n = i), L_sub ≤ 96 * x.1 ∧ 96 * x.1 < R_sub) :
    ((M.filter (fun x => (96 * x.1.toNat) / n = i)).card : ℝ) ≤ ((R_sub - L_sub : ℝ) + 95) / 96 := by
  let F := M.filter (fun x => (96 * x.1.toNat) / n = i)
  let S := F.image Prod.fst
  have hF_inj : Set.InjOn Prod.fst (F : Set Point) :=
    hinj.mono (fun x hx => hM (Finset.mem_filter.mp hx).1)
  have hF_card : F.card = S.card := (Finset.card_image_of_injOn hF_inj).symm
  have hS_bounds : ∀ z ∈ S, L_sub ≤ 96 * z ∧ 96 * z < R_sub := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
    exact hbounds x hx
  have hmul := card_mul_le_of_bounds (by norm_num : (0 : ℤ) < 96) hLR hS_bounds
  rw [hF_card]
  push_cast at hmul
  linarith

private theorem load_le_of_rising_line {n t : ℕ} (hn : 20000 ≤ n) (v : Point) :
    load (certifiedPlan cutoff0 eta0 n) v (1, 1) t ≤ 2 - 2 * cShortGap := by
  have hn_pos : 0 < n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  let L := lineVertices (RawNibbleTarget.grid n) v (1, 1)
  have hload : load (certifiedPlan cutoff0 eta0 n) v (1, 1) t ≤
      (∑ x ∈ L, (StaticDensityCertificate.entry ((96 * x.1.toNat) / n) ((96 * x.2.toNat) / n) : ℝ) / 1000) /
        (n : ℝ) := by
    rw [load_eq_sum_point_load_div]
    have hgrid : (certifiedPlan cutoff0 eta0 n).grid = RawNibbleTarget.grid n := rfl
    have hside : (certifiedPlan cutoff0 eta0 n).side = n := rfl
    rw [hgrid, hside]
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun x hx => certifiedPlan_point_cell_load_le hn_pos (Finset.mem_filter.mp hx).1) hnR.le
  have hinj : Set.InjOn Prod.fst (L : Set Point) := by
    intro x1 hx1 x2 hx2 heq
    have h1 := (Finset.mem_filter.mp hx1).2
    have h2 := (Finset.mem_filter.mp hx2).2
    unfold detFromLine at h1 h2
    exact Prod.ext heq (by linear_combination h1 - h2 + heq)
  let Δ : ℤ := 96 * (v.2 - v.1)
  let k0 : ℤ := Δ / n
  let r0 : ℤ := Δ % n
  have hr0_lo : 0 ≤ r0 := Int.emod_nonneg Δ (by omega)
  have hr0_hi : r0 < n := Int.emod_lt_of_pos Δ (by omega)
  have hΔ_eq : k0 * n + r0 = Δ := by
    dsimp only [k0, r0]
    rw [mul_comm]
    exact Int.mul_ediv_add_emod Δ n
  let L1 := L.filter (fun x => (96 * x.1.toNat) % n < (n - r0.toNat))
  let L2 := L.filter (fun x => (n - r0.toNat) ≤ (96 * x.1.toNat) % n)
  have hpart :
      (∑ x ∈ L, (StaticDensityCertificate.entry ((96 * x.1.toNat) / n) ((96 * x.2.toNat) / n) : ℝ) / 1000) =
      (∑ x ∈ L1, (StaticDensityCertificate.entry ((96 * x.1.toNat) / n) ((96 * x.2.toNat) / n) : ℝ) / 1000) +
      (∑ x ∈ L2, (StaticDensityCertificate.entry ((96 * x.1.toNat) / n) ((96 * x.2.toNat) / n) : ℝ) / 1000) := by
    rw [← Finset.sum_filter_add_sum_filter_not L (fun x => (96 * x.1.toNat) % n < (n - r0.toNat))]
    congr 2
    ext x
    simp [L2]
  have hx2_eq : ∀ x ∈ L, (96 * (x.2.toNat : ℤ)) = 96 * (x.1.toNat : ℤ) + Δ := by
    intro x hx
    have hxg := (RawNibbleTarget.mem_grid_iff n x).mp (Finset.mem_filter.mp hx).1
    unfold GridDensityTarget.inIntGrid at hxg
    have hdet := (Finset.mem_filter.mp hx).2
    unfold detFromLine at hdet
    have hx1_eq : (x.1.toNat : ℤ) = x.1 := Int.toNat_of_nonneg hxg.1
    have hx2_eq' : (x.2.toNat : ℤ) = x.2 := Int.toNat_of_nonneg hxg.2.2.1
    rw [hx1_eq, hx2_eq']
    dsimp only [Δ]
    linear_combination 96 * hdet
  have hdiv_add_mod_int : ∀ a : ℕ,
      (96 * (a : ℤ)) = ((96 * a / n : ℕ) : ℤ) * n + ((96 * a % n : ℕ) : ℤ) := by
    intro a
    have h1 : n * (96 * a / n) + 96 * a % n = 96 * a := Nat.div_add_mod (96 * a) n
    have h2 : ((n * (96 * a / n) + 96 * a % n : ℕ) : ℤ) = ((96 * a : ℕ) : ℤ) := by exact_mod_cast h1
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h2
    linarith
  have hL1_le :
      (∑ x ∈ L1, (StaticDensityCertificate.entry ((96 * x.1.toNat) / n) ((96 * x.2.toNat) / n) : ℝ) / 1000) ≤
        (((n - r0 : ℝ) + 95) / 96) * (166770 / 1000) := by
    have hr0_leR : (0 : ℝ) ≤ (n - r0 : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ n - r0)
    refine diag_fiber_sum_le hn_pos L1 (fun x hx => (Finset.mem_filter.mp (Finset.filter_subset _ _ hx)).1)
      (((n - r0 : ℝ) + 95) / 96) (by positivity) (fun i => ((i : ℤ) + k0).toNat) ?_ ?_ ?_
    · intro i _
      refine (diag_card_sub L hinj L1 (Finset.filter_subset _ _) i ((i : ℤ) * n) ((i : ℤ) * n + (n - r0))
        (by omega) fun x hx => ?_).trans_eq (by push_cast; ring)
      rcases Finset.mem_filter.mp hx with ⟨hx1, hxi⟩
      rcases Finset.mem_filter.mp hx1 with ⟨hxL, hmod⟩
      have hxg := (RawNibbleTarget.mem_grid_iff n x).mp (Finset.mem_filter.mp hxL).1
      unfold GridDensityTarget.inIntGrid at hxg
      have hx1_eq : (x.1.toNat : ℤ) = x.1 := Int.toNat_of_nonneg hxg.1
      have hdiv_eq := hdiv_add_mod_int x.1.toNat
      rw [hxi, hx1_eq] at hdiv_eq
      have hmodZ0 : (0 : ℤ) ≤ ((96 * x.1.toNat % n : ℕ) : ℤ) := Nat.cast_nonneg _
      have hmodZ : ((96 * x.1.toNat % n : ℕ) : ℤ) < n - r0 := by
        have h1 : 96 * x.1.toNat % n < n - r0.toNat := hmod
        have hr0_leN : r0.toNat ≤ n := by omega
        have h2 : ((96 * x.1.toNat % n : ℕ) : ℤ) < ((n - r0.toNat : ℕ) : ℤ) := by exact_mod_cast h1
        rwa [Int.ofNat_sub hr0_leN, Int.toNat_of_nonneg hr0_lo] at h2
      omega
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxL, hmod⟩
      have hrel := hx2_eq x hxL
      have hdiv_eq := hdiv_add_mod_int x.1.toNat
      have hmul : (96 * (x.2.toNat : ℤ)) =
          (((96 * x.1.toNat / n : ℕ) : ℤ) + k0) * n + (((96 * x.1.toNat % n : ℕ) : ℤ) + r0) := by
        linarith
      have hmodZ0 : (0 : ℤ) ≤ ((96 * x.1.toNat % n : ℕ) : ℤ) := Nat.cast_nonneg _
      have hmodZ : ((96 * x.1.toNat % n : ℕ) : ℤ) < n - r0 := by
        have h1 : 96 * x.1.toNat % n < n - r0.toNat := hmod
        have hr0_leN : r0.toNat ≤ n := by omega
        have h2 : ((96 * x.1.toNat % n : ℕ) : ℤ) < ((n - r0.toNat : ℕ) : ℤ) := by exact_mod_cast h1
        rwa [Int.ofNat_sub hr0_leN, Int.toNat_of_nonneg hr0_lo] at h2
      have hlo : (((96 * x.1.toNat / n : ℕ) : ℤ) + k0) * n ≤ 96 * (x.2.toNat : ℤ) := by linarith
      have hhi : 96 * (x.2.toNat : ℤ) < (((96 * x.1.toNat / n : ℕ) : ℤ) + k0 + 1) * n := by linarith
      have hnonneg : 0 ≤ ((96 * x.1.toNat / n : ℕ) : ℤ) + k0 := by
        by_contra hneg
        have hle0 : (((96 * x.1.toNat / n : ℕ) : ℤ) + k0 + 1) ≤ 0 := by omega
        have : (((96 * x.1.toNat / n : ℕ) : ℤ) + k0 + 1) * n ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hle0 (Nat.cast_nonneg n)
        have h20 : (0 : ℤ) ≤ 96 * (x.2.toNat : ℤ) := by positivity
        linarith
      let j : ℕ := (((96 * x.1.toNat / n : ℕ) : ℤ) + k0).toNat
      have hj_cast : (j : ℤ) = ((96 * x.1.toNat / n : ℕ) : ℤ) + k0 := Int.toNat_of_nonneg hnonneg
      have hloN : j * n ≤ 96 * x.2.toNat := by exact_mod_cast (hj_cast ▸ hlo)
      have hhiN : 96 * x.2.toNat < (j + 1) * n := by
        have hhi' : 96 * (x.2.toNat : ℤ) < ((j : ℤ) + 1) * n := by rwa [hj_cast]
        exact_mod_cast hhi'
      have h1 : j ≤ (96 * x.2.toNat) / n :=
        (Nat.le_div_iff_mul_le hn_pos).mpr (by simpa only [Nat.mul_comm] using hloN)
      have h2 : (96 * x.2.toNat) / n < j + 1 :=
        (Nat.div_lt_iff_lt_mul hn_pos).mpr (by simpa only [Nat.mul_comm] using hhiN)
      exact le_antisymm (Nat.lt_succ_iff.mp h2) h1
    · calc
        (∑ i ∈ Finset.range 96,
            if (L1.filter (fun x => (96 * x.1.toNat) / n = i)).Nonempty
            then (StaticDensityCertificate.entry i ((i : ℤ) + k0).toNat : ℝ) else 0)
            ≤ ∑ i ∈ Finset.range 96,
                if 0 ≤ (i : ℤ) + k0 ∧ (i : ℤ) + k0 < 96
                then (StaticDensityCertificate.entry i ((i : ℤ) + k0).toNat : ℝ) else 0 := by
              refine Finset.sum_le_sum fun i _ => ?_
              by_cases hne : (L1.filter (fun x => (96 * x.1.toNat) / n = i)).Nonempty
              · rcases hne with ⟨x, hx⟩
                rcases Finset.mem_filter.mp hx with ⟨hx1, hxi⟩
                rcases Finset.mem_filter.mp hx1 with ⟨hxL, hmod⟩
                have hxg := (RawNibbleTarget.mem_grid_iff n x).mp (Finset.mem_filter.mp hxL).1
                unfold GridDensityTarget.inIntGrid at hxg
                have hrel := hx2_eq x hxL
                have hdiv_eq := hdiv_add_mod_int x.1.toNat
                rw [hxi] at hdiv_eq
                have hmul : (96 * (x.2.toNat : ℤ)) =
                    ((i : ℤ) + k0) * n + (((96 * x.1.toNat % n : ℕ) : ℤ) + r0) := by
                  linarith
                have hmodZ0 : (0 : ℤ) ≤ ((96 * x.1.toNat % n : ℕ) : ℤ) := Nat.cast_nonneg _
                have hmodZ : ((96 * x.1.toNat % n : ℕ) : ℤ) < n - r0 := by
                  have h1 : 96 * x.1.toNat % n < n - r0.toNat := hmod
                  have hr0_leN : r0.toNat ≤ n := by omega
                  have h2 : ((96 * x.1.toNat % n : ℕ) : ℤ) < ((n - r0.toNat : ℕ) : ℤ) := by exact_mod_cast h1
                  rwa [Int.ofNat_sub hr0_leN, Int.toNat_of_nonneg hr0_lo] at h2
                have hnonneg : 0 ≤ (i : ℤ) + k0 := by
                  by_contra hneg
                  have hle0 : (i : ℤ) + k0 + 1 ≤ 0 := by omega
                  have : ((i : ℤ) + k0 + 1) * n ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle0 (Nat.cast_nonneg n)
                  have h20 : (0 : ℤ) ≤ 96 * (x.2.toNat : ℤ) := by positivity
                  linarith
                have hlt96 : (i : ℤ) + k0 < 96 := by
                  by_contra hge
                  have hge96 : (96 : ℤ) ≤ (i : ℤ) + k0 := by omega
                  have h1 : (96 : ℤ) * n ≤ ((i : ℤ) + k0) * n :=
                    mul_le_mul_of_nonneg_right hge96 (Nat.cast_nonneg n)
                  have h2 : 96 * (x.2.toNat : ℤ) < 96 * (n : ℤ) := by omega
                  linarith
                have hne' : (L1.filter (fun x => (96 * x.1.toNat) / n = i)).Nonempty :=
                  ⟨x, Finset.mem_filter.mpr ⟨hx1, hxi⟩⟩
                simp only [hne', ↓reduceIte, hnonneg, hlt96, and_self]
                exact le_rfl
              · simp only [hne, ↓reduceIte]
                split_ifs <;> simp
        _ ≤ 166770 := rising_sum_bound k0
  have hL2_le :
      (∑ x ∈ L2, (StaticDensityCertificate.entry ((96 * x.1.toNat) / n) ((96 * x.2.toNat) / n) : ℝ) / 1000) ≤
        (((r0 : ℝ) + 95) / 96) * (166770 / 1000) := by
    have hr0_geR : (0 : ℝ) ≤ (r0 : ℝ) := by exact_mod_cast hr0_lo
    refine diag_fiber_sum_le hn_pos L2 (fun x hx => (Finset.mem_filter.mp (Finset.filter_subset _ _ hx)).1)
      (((r0 : ℝ) + 95) / 96) (by positivity) (fun i => ((i : ℤ) + k0 + 1).toNat) ?_ ?_ ?_
    · intro i _
      refine (diag_card_sub L hinj L2 (Finset.filter_subset _ _) i ((i : ℤ) * n + (n - r0)) (((i : ℤ) + 1) * n)
        (by nlinarith [hr0_lo]) fun x hx => ?_).trans_eq (by push_cast; ring)
      rcases Finset.mem_filter.mp hx with ⟨hx2, hxi⟩
      rcases Finset.mem_filter.mp hx2 with ⟨hxL, hmod⟩
      have hxg := (RawNibbleTarget.mem_grid_iff n x).mp (Finset.mem_filter.mp hxL).1
      unfold GridDensityTarget.inIntGrid at hxg
      have hx1_eq : (x.1.toNat : ℤ) = x.1 := Int.toNat_of_nonneg hxg.1
      have hdiv_eq := hdiv_add_mod_int x.1.toNat
      rw [hxi, hx1_eq] at hdiv_eq
      have hmod_lt : ((96 * x.1.toNat % n : ℕ) : ℤ) < n := by
        exact_mod_cast Nat.mod_lt (96 * x.1.toNat) hn_pos
      have hmodZ : n - r0 ≤ ((96 * x.1.toNat % n : ℕ) : ℤ) := by
        have h1 : n - r0.toNat ≤ 96 * x.1.toNat % n := hmod
        have hr0_leN : r0.toNat ≤ n := by omega
        have h2 : ((n - r0.toNat : ℕ) : ℤ) ≤ ((96 * x.1.toNat % n : ℕ) : ℤ) := by exact_mod_cast h1
        rwa [Int.ofNat_sub hr0_leN, Int.toNat_of_nonneg hr0_lo] at h2
      exact ⟨by linarith, by linarith⟩
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxL, hmod⟩
      have hrel := hx2_eq x hxL
      have hdiv_eq := hdiv_add_mod_int x.1.toNat
      have hmul : (96 * (x.2.toNat : ℤ)) =
          (((96 * x.1.toNat / n : ℕ) : ℤ) + k0 + 1) * n + (((96 * x.1.toNat % n : ℕ) : ℤ) + r0 - n) := by
        linarith
      have hmodZ : n - r0 ≤ ((96 * x.1.toNat % n : ℕ) : ℤ) := by
        have h1 : n - r0.toNat ≤ 96 * x.1.toNat % n := hmod
        have hr0_leN : r0.toNat ≤ n := by omega
        have h2 : ((n - r0.toNat : ℕ) : ℤ) ≤ ((96 * x.1.toNat % n : ℕ) : ℤ) := by exact_mod_cast h1
        rwa [Int.ofNat_sub hr0_leN, Int.toNat_of_nonneg hr0_lo] at h2
      have hmod_lt : ((96 * x.1.toNat % n : ℕ) : ℤ) < n := by exact_mod_cast Nat.mod_lt (96 * x.1.toNat) hn_pos
      have hlo : (((96 * x.1.toNat / n : ℕ) : ℤ) + k0 + 1) * n ≤ 96 * (x.2.toNat : ℤ) := by linarith
      have hhi : 96 * (x.2.toNat : ℤ) < (((96 * x.1.toNat / n : ℕ) : ℤ) + k0 + 1 + 1) * n := by linarith
      have hnonneg : 0 ≤ ((96 * x.1.toNat / n : ℕ) : ℤ) + k0 + 1 := by
        by_contra hneg
        have hle0 : (((96 * x.1.toNat / n : ℕ) : ℤ) + k0 + 1 + 1) ≤ 0 := by omega
        have : (((96 * x.1.toNat / n : ℕ) : ℤ) + k0 + 1 + 1) * n ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hle0 (Nat.cast_nonneg n)
        have h20 : (0 : ℤ) ≤ 96 * (x.2.toNat : ℤ) := by positivity
        linarith
      let j : ℕ := (((96 * x.1.toNat / n : ℕ) : ℤ) + k0 + 1).toNat
      have hj_cast : (j : ℤ) = ((96 * x.1.toNat / n : ℕ) : ℤ) + k0 + 1 := Int.toNat_of_nonneg hnonneg
      have hloN : j * n ≤ 96 * x.2.toNat := by exact_mod_cast (hj_cast ▸ hlo)
      have hhiN : 96 * x.2.toNat < (j + 1) * n := by
        have hhi' : 96 * (x.2.toNat : ℤ) < ((j : ℤ) + 1) * n := by rwa [hj_cast]
        exact_mod_cast hhi'
      have h1 : j ≤ (96 * x.2.toNat) / n :=
        (Nat.le_div_iff_mul_le hn_pos).mpr (by simpa only [Nat.mul_comm] using hloN)
      have h2 : (96 * x.2.toNat) / n < j + 1 :=
        (Nat.div_lt_iff_lt_mul hn_pos).mpr (by simpa only [Nat.mul_comm] using hhiN)
      exact le_antisymm (Nat.lt_succ_iff.mp h2) h1
    · calc
        (∑ i ∈ Finset.range 96,
            if (L2.filter (fun x => (96 * x.1.toNat) / n = i)).Nonempty
            then (StaticDensityCertificate.entry i ((i : ℤ) + k0 + 1).toNat : ℝ) else 0)
            ≤ ∑ i ∈ Finset.range 96,
                if 0 ≤ (i : ℤ) + (k0 + 1) ∧ (i : ℤ) + (k0 + 1) < 96
                then (StaticDensityCertificate.entry i ((i : ℤ) + (k0 + 1)).toNat : ℝ) else 0 := by
              refine Finset.sum_le_sum fun i _ => ?_
              by_cases hne : (L2.filter (fun x => (96 * x.1.toNat) / n = i)).Nonempty
              · rcases hne with ⟨x, hx⟩
                rcases Finset.mem_filter.mp hx with ⟨hx2, hxi⟩
                rcases Finset.mem_filter.mp hx2 with ⟨hxL, hmod⟩
                have hxg := (RawNibbleTarget.mem_grid_iff n x).mp (Finset.mem_filter.mp hxL).1
                unfold GridDensityTarget.inIntGrid at hxg
                have hrel := hx2_eq x hxL
                have hdiv_eq := hdiv_add_mod_int x.1.toNat
                rw [hxi] at hdiv_eq
                have hmul : (96 * (x.2.toNat : ℤ)) =
                    ((i : ℤ) + (k0 + 1)) * n + (((96 * x.1.toNat % n : ℕ) : ℤ) + r0 - n) := by
                  linarith
                have hmodZ : n - r0 ≤ ((96 * x.1.toNat % n : ℕ) : ℤ) := by
                  have h1 : n - r0.toNat ≤ 96 * x.1.toNat % n := hmod
                  have hr0_leN : r0.toNat ≤ n := by omega
                  have h2 : ((n - r0.toNat : ℕ) : ℤ) ≤ ((96 * x.1.toNat % n : ℕ) : ℤ) := by exact_mod_cast h1
                  rwa [Int.ofNat_sub hr0_leN, Int.toNat_of_nonneg hr0_lo] at h2
                have hmod_lt : ((96 * x.1.toNat % n : ℕ) : ℤ) < n := by
                  exact_mod_cast Nat.mod_lt (96 * x.1.toNat) hn_pos
                have hnonneg : 0 ≤ (i : ℤ) + (k0 + 1) := by
                  by_contra hneg
                  have hle0 : (i : ℤ) + (k0 + 1) + 1 ≤ 0 := by omega
                  have : ((i : ℤ) + (k0 + 1) + 1) * n ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle0 (Nat.cast_nonneg n)
                  have h20 : (0 : ℤ) ≤ 96 * (x.2.toNat : ℤ) := by positivity
                  linarith
                have hlt96 : (i : ℤ) + (k0 + 1) < 96 := by
                  by_contra hge
                  have hge96 : (96 : ℤ) ≤ (i : ℤ) + (k0 + 1) := by omega
                  have h1 : (96 : ℤ) * n ≤ ((i : ℤ) + (k0 + 1)) * n :=
                    mul_le_mul_of_nonneg_right hge96 (Nat.cast_nonneg n)
                  have h2 : 96 * (x.2.toNat : ℤ) < 96 * (n : ℤ) := by omega
                  linarith
                have heq_toNat : ((i : ℤ) + k0 + 1).toNat = ((i : ℤ) + (k0 + 1)).toNat := by
                  congr 1; ring
                have hne' : (L2.filter (fun x => (96 * x.1.toNat) / n = i)).Nonempty :=
                  ⟨x, Finset.mem_filter.mpr ⟨hx2, hxi⟩⟩
                simp only [hne', ↓reduceIte, hnonneg, hlt96, and_self, heq_toNat]
                exact le_rfl
              · simp only [hne, ↓reduceIte]
                split_ifs <;> simp
        _ ≤ 166770 := rising_sum_bound (k0 + 1)
  have hsum_all := hpart.trans_le (add_le_add hL1_le hL2_le)
  have hdiv_final :
      ((((n - r0 : ℝ) + 95) / 96) * (166770 / 1000) +
       (((r0 : ℝ) + 95) / 96) * (166770 / 1000)) / (n : ℝ) ≤ 2 - 2 * cShortGap := by
    have hn20000 : (20000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [div_le_iff₀ hnR]
    unfold cShortGap
    linarith
  exact hload.trans ((div_le_div_of_nonneg_right hsum_all hnR.le).trans hdiv_final)

private theorem load_le_of_falling_line {n t : ℕ} (hn : 20000 ≤ n) (v : Point) :
    load (certifiedPlan cutoff0 eta0 n) v (1, -1) t ≤ 2 - 2 * cShortGap := by
  have hn_pos : 0 < n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  let L := lineVertices (RawNibbleTarget.grid n) v (1, -1)
  have hload : load (certifiedPlan cutoff0 eta0 n) v (1, -1) t ≤
      (∑ x ∈ L, (StaticDensityCertificate.entry ((96 * x.1.toNat) / n) ((96 * x.2.toNat) / n) : ℝ) / 1000) /
        (n : ℝ) := by
    rw [load_eq_sum_point_load_div]
    have hgrid : (certifiedPlan cutoff0 eta0 n).grid = RawNibbleTarget.grid n := rfl
    have hside : (certifiedPlan cutoff0 eta0 n).side = n := rfl
    rw [hgrid, hside]
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun x hx => certifiedPlan_point_cell_load_le hn_pos (Finset.mem_filter.mp hx).1) hnR.le
  have hinj : Set.InjOn Prod.fst (L : Set Point) := by
    intro x1 hx1 x2 hx2 heq
    have h1 := (Finset.mem_filter.mp hx1).2
    have h2 := (Finset.mem_filter.mp hx2).2
    unfold detFromLine at h1 h2
    exact Prod.ext heq (by linear_combination h1 - h2 - heq)
  let Δ : ℤ := 96 * (v.2 + v.1)
  let k0 : ℤ := Δ / n
  let r0 : ℤ := Δ % n
  have hr0_lo : 0 ≤ r0 := Int.emod_nonneg Δ (by omega)
  have hr0_hi : r0 < n := Int.emod_lt_of_pos Δ (by omega)
  have hΔ_eq : k0 * n + r0 = Δ := by
    dsimp only [k0, r0]
    rw [mul_comm]
    exact Int.mul_ediv_add_emod Δ n
  let L1 := L.filter (fun x => (96 * x.1.toNat) % n < r0.toNat + 1)
  let L2 := L.filter (fun x => r0.toNat + 1 ≤ (96 * x.1.toNat) % n)
  have hpart :
      (∑ x ∈ L, (StaticDensityCertificate.entry ((96 * x.1.toNat) / n) ((96 * x.2.toNat) / n) : ℝ) / 1000) =
      (∑ x ∈ L1, (StaticDensityCertificate.entry ((96 * x.1.toNat) / n) ((96 * x.2.toNat) / n) : ℝ) / 1000) +
      (∑ x ∈ L2, (StaticDensityCertificate.entry ((96 * x.1.toNat) / n) ((96 * x.2.toNat) / n) : ℝ) / 1000) := by
    rw [← Finset.sum_filter_add_sum_filter_not L (fun x => (96 * x.1.toNat) % n < r0.toNat + 1)]
    congr 2
    ext x
    simp [L2]
  have hx2_eq : ∀ x ∈ L, (96 * (x.2.toNat : ℤ)) = Δ - 96 * (x.1.toNat : ℤ) := by
    intro x hx
    have hxg := (RawNibbleTarget.mem_grid_iff n x).mp (Finset.mem_filter.mp hx).1
    unfold GridDensityTarget.inIntGrid at hxg
    have hdet := (Finset.mem_filter.mp hx).2
    unfold detFromLine at hdet
    have hx1_eq : (x.1.toNat : ℤ) = x.1 := Int.toNat_of_nonneg hxg.1
    have hx2_eq' : (x.2.toNat : ℤ) = x.2 := Int.toNat_of_nonneg hxg.2.2.1
    rw [hx1_eq, hx2_eq']
    dsimp only [Δ]
    linear_combination 96 * hdet
  have hdiv_add_mod_int : ∀ a : ℕ,
      (96 * (a : ℤ)) = ((96 * a / n : ℕ) : ℤ) * n + ((96 * a % n : ℕ) : ℤ) := by
    intro a
    have h1 : n * (96 * a / n) + 96 * a % n = 96 * a := Nat.div_add_mod (96 * a) n
    have h2 : ((n * (96 * a / n) + 96 * a % n : ℕ) : ℤ) = ((96 * a : ℕ) : ℤ) := by exact_mod_cast h1
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h2
    linarith
  have hL1_le :
      (∑ x ∈ L1, (StaticDensityCertificate.entry ((96 * x.1.toNat) / n) ((96 * x.2.toNat) / n) : ℝ) / 1000) ≤
        (((r0 + 1 : ℝ) + 95) / 96) * (166770 / 1000) := by
    have hr0_geR : (0 : ℝ) ≤ (r0 + 1 : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ r0 + 1)
    refine diag_fiber_sum_le hn_pos L1 (fun x hx => (Finset.mem_filter.mp (Finset.filter_subset _ _ hx)).1)
      (((r0 + 1 : ℝ) + 95) / 96) (by positivity) (fun i => (k0 - (i : ℤ)).toNat) ?_ ?_ ?_
    · intro i _
      refine (diag_card_sub L hinj L1 (Finset.filter_subset _ _) i ((i : ℤ) * n) ((i : ℤ) * n + (r0 + 1))
        (by omega) fun x hx => ?_).trans_eq (by push_cast; ring)
      rcases Finset.mem_filter.mp hx with ⟨hx1, hxi⟩
      rcases Finset.mem_filter.mp hx1 with ⟨hxL, hmod⟩
      have hxg := (RawNibbleTarget.mem_grid_iff n x).mp (Finset.mem_filter.mp hxL).1
      unfold GridDensityTarget.inIntGrid at hxg
      have hx1_eq : (x.1.toNat : ℤ) = x.1 := Int.toNat_of_nonneg hxg.1
      have hdiv_eq := hdiv_add_mod_int x.1.toNat
      rw [hxi, hx1_eq] at hdiv_eq
      have hmodZ0 : (0 : ℤ) ≤ ((96 * x.1.toNat % n : ℕ) : ℤ) := Nat.cast_nonneg _
      have hmodZ : ((96 * x.1.toNat % n : ℕ) : ℤ) < r0 + 1 := by
        have h1 : 96 * x.1.toNat % n < r0.toNat + 1 := hmod
        have h2 : ((96 * x.1.toNat % n : ℕ) : ℤ) < ((r0.toNat + 1 : ℕ) : ℤ) := by exact_mod_cast h1
        push_cast at h2
        rwa [Int.toNat_of_nonneg hr0_lo] at h2
      omega
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxL, hmod⟩
      have hrel := hx2_eq x hxL
      have hdiv_eq := hdiv_add_mod_int x.1.toNat
      have hmul : (96 * (x.2.toNat : ℤ)) =
          (k0 - ((96 * x.1.toNat / n : ℕ) : ℤ)) * n + (r0 - ((96 * x.1.toNat % n : ℕ) : ℤ)) := by
        linarith
      have hmodZ0 : (0 : ℤ) ≤ ((96 * x.1.toNat % n : ℕ) : ℤ) := Nat.cast_nonneg _
      have hmodZ : ((96 * x.1.toNat % n : ℕ) : ℤ) ≤ r0 := by
        have h1 : 96 * x.1.toNat % n < r0.toNat + 1 := hmod
        have h2 : ((96 * x.1.toNat % n : ℕ) : ℤ) < ((r0.toNat + 1 : ℕ) : ℤ) := by exact_mod_cast h1
        push_cast at h2
        rw [Int.toNat_of_nonneg hr0_lo] at h2
        omega
      have hlo : (k0 - ((96 * x.1.toNat / n : ℕ) : ℤ)) * n ≤ 96 * (x.2.toNat : ℤ) := by linarith
      have hhi : 96 * (x.2.toNat : ℤ) < (k0 - ((96 * x.1.toNat / n : ℕ) : ℤ) + 1) * n := by linarith
      have hnonneg : 0 ≤ k0 - ((96 * x.1.toNat / n : ℕ) : ℤ) := by
        by_contra hneg
        have hle0 : (k0 - ((96 * x.1.toNat / n : ℕ) : ℤ) + 1) ≤ 0 := by omega
        have : (k0 - ((96 * x.1.toNat / n : ℕ) : ℤ) + 1) * n ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hle0 (Nat.cast_nonneg n)
        have h20 : (0 : ℤ) ≤ 96 * (x.2.toNat : ℤ) := by positivity
        linarith
      let j : ℕ := (k0 - ((96 * x.1.toNat / n : ℕ) : ℤ)).toNat
      have hj_cast : (j : ℤ) = k0 - ((96 * x.1.toNat / n : ℕ) : ℤ) := Int.toNat_of_nonneg hnonneg
      have hloN : j * n ≤ 96 * x.2.toNat := by exact_mod_cast (hj_cast ▸ hlo)
      have hhiN : 96 * x.2.toNat < (j + 1) * n := by
        have hhi' : 96 * (x.2.toNat : ℤ) < ((j : ℤ) + 1) * n := by rwa [hj_cast]
        exact_mod_cast hhi'
      have h1 : j ≤ (96 * x.2.toNat) / n :=
        (Nat.le_div_iff_mul_le hn_pos).mpr (by simpa only [Nat.mul_comm] using hloN)
      have h2 : (96 * x.2.toNat) / n < j + 1 :=
        (Nat.div_lt_iff_lt_mul hn_pos).mpr (by simpa only [Nat.mul_comm] using hhiN)
      exact le_antisymm (Nat.lt_succ_iff.mp h2) h1
    · calc
        (∑ i ∈ Finset.range 96,
            if (L1.filter (fun x => (96 * x.1.toNat) / n = i)).Nonempty
            then (StaticDensityCertificate.entry i (k0 - (i : ℤ)).toNat : ℝ) else 0)
            ≤ ∑ i ∈ Finset.range 96,
                if 0 ≤ k0 - (i : ℤ) ∧ k0 - (i : ℤ) < 96
                then (StaticDensityCertificate.entry i (k0 - (i : ℤ)).toNat : ℝ) else 0 := by
              refine Finset.sum_le_sum fun i _ => ?_
              by_cases hne : (L1.filter (fun x => (96 * x.1.toNat) / n = i)).Nonempty
              · rcases hne with ⟨x, hx⟩
                rcases Finset.mem_filter.mp hx with ⟨hx1, hxi⟩
                rcases Finset.mem_filter.mp hx1 with ⟨hxL, hmod⟩
                have hxg := (RawNibbleTarget.mem_grid_iff n x).mp (Finset.mem_filter.mp hxL).1
                unfold GridDensityTarget.inIntGrid at hxg
                have hrel := hx2_eq x hxL
                have hdiv_eq := hdiv_add_mod_int x.1.toNat
                rw [hxi] at hdiv_eq
                have hmul : (96 * (x.2.toNat : ℤ)) =
                    (k0 - (i : ℤ)) * n + (r0 - ((96 * x.1.toNat % n : ℕ) : ℤ)) := by
                  linarith
                have hmodZ0 : (0 : ℤ) ≤ ((96 * x.1.toNat % n : ℕ) : ℤ) := Nat.cast_nonneg _
                have hmodZ : ((96 * x.1.toNat % n : ℕ) : ℤ) ≤ r0 := by
                  have h1 : 96 * x.1.toNat % n < r0.toNat + 1 := hmod
                  have h2 : ((96 * x.1.toNat % n : ℕ) : ℤ) < ((r0.toNat + 1 : ℕ) : ℤ) := by exact_mod_cast h1
                  push_cast at h2
                  rw [Int.toNat_of_nonneg hr0_lo] at h2
                  omega
                have hnonneg : 0 ≤ k0 - (i : ℤ) := by
                  by_contra hneg
                  have hle0 : k0 - (i : ℤ) + 1 ≤ 0 := by omega
                  have : (k0 - (i : ℤ) + 1) * n ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle0 (Nat.cast_nonneg n)
                  have h20 : (0 : ℤ) ≤ 96 * (x.2.toNat : ℤ) := by positivity
                  linarith
                have hlt96 : k0 - (i : ℤ) < 96 := by
                  by_contra hge
                  have hge96 : (96 : ℤ) ≤ k0 - (i : ℤ) := by omega
                  have h1 : (96 : ℤ) * n ≤ (k0 - (i : ℤ)) * n :=
                    mul_le_mul_of_nonneg_right hge96 (Nat.cast_nonneg n)
                  have h2 : 96 * (x.2.toNat : ℤ) < 96 * (n : ℤ) := by omega
                  linarith
                have hne' : (L1.filter (fun x => (96 * x.1.toNat) / n = i)).Nonempty :=
                  ⟨x, Finset.mem_filter.mpr ⟨hx1, hxi⟩⟩
                simp only [hne', ↓reduceIte, hnonneg, hlt96, and_self]
                exact le_rfl
              · simp only [hne, ↓reduceIte]
                split_ifs <;> simp
        _ ≤ 166770 := falling_sum_bound k0
  have hL2_le :
      (∑ x ∈ L2, (StaticDensityCertificate.entry ((96 * x.1.toNat) / n) ((96 * x.2.toNat) / n) : ℝ) / 1000) ≤
        (((n - (r0 + 1) : ℝ) + 95) / 96) * (166770 / 1000) := by
    have hr0_leR : (0 : ℝ) ≤ (n - (r0 + 1) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ n - (r0 + 1))
    refine diag_fiber_sum_le hn_pos L2 (fun x hx => (Finset.mem_filter.mp (Finset.filter_subset _ _ hx)).1)
      (((n - (r0 + 1) : ℝ) + 95) / 96) (by positivity) (fun i => (k0 - 1 - (i : ℤ)).toNat) ?_ ?_ ?_
    · intro i _
      refine (diag_card_sub L hinj L2 (Finset.filter_subset _ _) i ((i : ℤ) * n + (r0 + 1)) (((i : ℤ) + 1) * n)
        (by nlinarith [hr0_hi]) fun x hx => ?_).trans_eq (by push_cast; ring)
      rcases Finset.mem_filter.mp hx with ⟨hx2, hxi⟩
      rcases Finset.mem_filter.mp hx2 with ⟨hxL, hmod⟩
      have hxg := (RawNibbleTarget.mem_grid_iff n x).mp (Finset.mem_filter.mp hxL).1
      unfold GridDensityTarget.inIntGrid at hxg
      have hx1_eq : (x.1.toNat : ℤ) = x.1 := Int.toNat_of_nonneg hxg.1
      have hdiv_eq := hdiv_add_mod_int x.1.toNat
      rw [hxi, hx1_eq] at hdiv_eq
      have hmod_lt : ((96 * x.1.toNat % n : ℕ) : ℤ) < n := by
        exact_mod_cast Nat.mod_lt (96 * x.1.toNat) hn_pos
      have hmodZ : r0 + 1 ≤ ((96 * x.1.toNat % n : ℕ) : ℤ) := by
        have h1 : r0.toNat + 1 ≤ 96 * x.1.toNat % n := hmod
        have h2 : ((r0.toNat + 1 : ℕ) : ℤ) ≤ ((96 * x.1.toNat % n : ℕ) : ℤ) := by exact_mod_cast h1
        push_cast at h2
        rwa [Int.toNat_of_nonneg hr0_lo] at h2
      exact ⟨by linarith, by linarith⟩
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxL, hmod⟩
      have hrel := hx2_eq x hxL
      have hdiv_eq := hdiv_add_mod_int x.1.toNat
      have hmul : (96 * (x.2.toNat : ℤ)) =
          (k0 - 1 - ((96 * x.1.toNat / n : ℕ) : ℤ)) * n + (n + r0 - ((96 * x.1.toNat % n : ℕ) : ℤ)) := by
        linarith
      have hmodZ : r0 + 1 ≤ ((96 * x.1.toNat % n : ℕ) : ℤ) := by
        have h1 : r0.toNat + 1 ≤ 96 * x.1.toNat % n := hmod
        have h2 : ((r0.toNat + 1 : ℕ) : ℤ) ≤ ((96 * x.1.toNat % n : ℕ) : ℤ) := by exact_mod_cast h1
        push_cast at h2
        rwa [Int.toNat_of_nonneg hr0_lo] at h2
      have hmod_lt : ((96 * x.1.toNat % n : ℕ) : ℤ) < n := by exact_mod_cast Nat.mod_lt (96 * x.1.toNat) hn_pos
      have hlo : (k0 - 1 - ((96 * x.1.toNat / n : ℕ) : ℤ)) * n ≤ 96 * (x.2.toNat : ℤ) := by linarith
      have hhi : 96 * (x.2.toNat : ℤ) < (k0 - 1 - ((96 * x.1.toNat / n : ℕ) : ℤ) + 1) * n := by linarith
      have hnonneg : 0 ≤ k0 - 1 - ((96 * x.1.toNat / n : ℕ) : ℤ) := by
        by_contra hneg
        have hle0 : (k0 - 1 - ((96 * x.1.toNat / n : ℕ) : ℤ) + 1) ≤ 0 := by omega
        have : (k0 - 1 - ((96 * x.1.toNat / n : ℕ) : ℤ) + 1) * n ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hle0 (Nat.cast_nonneg n)
        have h20 : (0 : ℤ) ≤ 96 * (x.2.toNat : ℤ) := by positivity
        linarith
      let j : ℕ := (k0 - 1 - ((96 * x.1.toNat / n : ℕ) : ℤ)).toNat
      have hj_cast : (j : ℤ) = k0 - 1 - ((96 * x.1.toNat / n : ℕ) : ℤ) := Int.toNat_of_nonneg hnonneg
      have hloN : j * n ≤ 96 * x.2.toNat := by exact_mod_cast (hj_cast ▸ hlo)
      have hhiN : 96 * x.2.toNat < (j + 1) * n := by
        have hhi' : 96 * (x.2.toNat : ℤ) < ((j : ℤ) + 1) * n := by rwa [hj_cast]
        exact_mod_cast hhi'
      have h1 : j ≤ (96 * x.2.toNat) / n :=
        (Nat.le_div_iff_mul_le hn_pos).mpr (by simpa only [Nat.mul_comm] using hloN)
      have h2 : (96 * x.2.toNat) / n < j + 1 :=
        (Nat.div_lt_iff_lt_mul hn_pos).mpr (by simpa only [Nat.mul_comm] using hhiN)
      exact le_antisymm (Nat.lt_succ_iff.mp h2) h1
    · calc
        (∑ i ∈ Finset.range 96,
            if (L2.filter (fun x => (96 * x.1.toNat) / n = i)).Nonempty
            then (StaticDensityCertificate.entry i (k0 - 1 - (i : ℤ)).toNat : ℝ) else 0)
            ≤ ∑ i ∈ Finset.range 96,
                if 0 ≤ (k0 - 1) - (i : ℤ) ∧ (k0 - 1) - (i : ℤ) < 96
                then (StaticDensityCertificate.entry i ((k0 - 1) - (i : ℤ)).toNat : ℝ) else 0 := by
              refine Finset.sum_le_sum fun i _ => ?_
              by_cases hne : (L2.filter (fun x => (96 * x.1.toNat) / n = i)).Nonempty
              · rcases hne with ⟨x, hx⟩
                rcases Finset.mem_filter.mp hx with ⟨hx2, hxi⟩
                rcases Finset.mem_filter.mp hx2 with ⟨hxL, hmod⟩
                have hxg := (RawNibbleTarget.mem_grid_iff n x).mp (Finset.mem_filter.mp hxL).1
                unfold GridDensityTarget.inIntGrid at hxg
                have hrel := hx2_eq x hxL
                have hdiv_eq := hdiv_add_mod_int x.1.toNat
                rw [hxi] at hdiv_eq
                have hmul : (96 * (x.2.toNat : ℤ)) =
                    ((k0 - 1) - (i : ℤ)) * n + (n + r0 - ((96 * x.1.toNat % n : ℕ) : ℤ)) := by
                  linarith
                have hmodZ : r0 + 1 ≤ ((96 * x.1.toNat % n : ℕ) : ℤ) := by
                  have h1 : r0.toNat + 1 ≤ 96 * x.1.toNat % n := hmod
                  have h2 : ((r0.toNat + 1 : ℕ) : ℤ) ≤ ((96 * x.1.toNat % n : ℕ) : ℤ) := by exact_mod_cast h1
                  push_cast at h2
                  rwa [Int.toNat_of_nonneg hr0_lo] at h2
                have hmod_lt : ((96 * x.1.toNat % n : ℕ) : ℤ) < n := by
                  exact_mod_cast Nat.mod_lt (96 * x.1.toNat) hn_pos
                have hnonneg : 0 ≤ (k0 - 1) - (i : ℤ) := by
                  by_contra hneg
                  have hle0 : (k0 - 1) - (i : ℤ) + 1 ≤ 0 := by omega
                  have : ((k0 - 1) - (i : ℤ) + 1) * n ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle0 (Nat.cast_nonneg n)
                  have h20 : (0 : ℤ) ≤ 96 * (x.2.toNat : ℤ) := by positivity
                  linarith
                have hlt96 : (k0 - 1) - (i : ℤ) < 96 := by
                  by_contra hge
                  have hge96 : (96 : ℤ) ≤ (k0 - 1) - (i : ℤ) := by omega
                  have h1 : (96 : ℤ) * n ≤ ((k0 - 1) - (i : ℤ)) * n :=
                    mul_le_mul_of_nonneg_right hge96 (Nat.cast_nonneg n)
                  have h2 : 96 * (x.2.toNat : ℤ) < 96 * (n : ℤ) := by omega
                  linarith
                have hne' : (L2.filter (fun x => (96 * x.1.toNat) / n = i)).Nonempty :=
                  ⟨x, Finset.mem_filter.mpr ⟨hx2, hxi⟩⟩
                simp only [hne', ↓reduceIte, hnonneg, hlt96, and_self]
                exact le_rfl
              · simp only [hne, ↓reduceIte]
                split_ifs <;> simp
        _ ≤ 166770 := falling_sum_bound (k0 - 1)
  have hsum_all := hpart.trans_le (add_le_add hL1_le hL2_le)
  have hdiv_final :
      ((((r0 + 1 : ℝ) + 95) / 96) * (166770 / 1000) +
       (((n - (r0 + 1) : ℝ) + 95) / 96) * (166770 / 1000)) / (n : ℝ) ≤ 2 - 2 * cShortGap := by
    have hn20000 : (20000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [div_le_iff₀ hnR]
    unfold cShortGap
    linarith
  exact hload.trans ((div_le_div_of_nonneg_right hsum_all hnR.le).trans hdiv_final)

/-- Same bound with the `shortDirections` membership already decomposed.
Callers working at the concrete `cutoff0` must use this form: reducing
`mem_shortDirections_iff.mp` on `d ∈ shortDirections cutoff0` unfolds a
`cutoff0`-sized filter and overflows the elaborator stack. -/
theorem certifiedPlan_load_le_gap_of_short {n t : ℕ} (hn : cutoff0 ≤ n) (v d : Point)
    (hsize : directionSize d ≤ cutoff0) (hprim : Int.gcd d.1 d.2 = 1)
    (horient : 0 < d.1 ∨ d = (0, 1)) :
    load (certifiedPlan cutoff0 eta0 n) v d t ≤ 2 - 2 * cShortGap := by
  have hdn : directionSize d ≤ n := hsize.trans hn
  have hn20000 : 20000 ≤ n := by
    have : 20000 ≤ cutoff0 := by norm_num [cutoff0]
    omega
  by_cases hd3 : 3 ≤ directionSize d
  · exact certifiedPlan_load_le_gap_of_ge_three v d hprim hd3 hdn
  · by_cases hd2 : directionSize d = 2
    · exact certifiedPlan_load_le_gap_of_two (by omega) v d hprim hd2
    · have hd1 : directionSize d = 1 := by
        have hpos : 0 < directionSize d := by
          unfold directionSize
          rcases horient with h | rfl <;> omega
        omega
      unfold directionSize at hd1
      have hcases : d = (1, 0) ∨ d = (0, 1) ∨ d = (1, 1) ∨ d = (1, -1) := by
        rcases horient with h | rfl
        · have hd1_eq : d.1 = 1 := by omega
          have hd2_le : d.2 = 0 ∨ d.2 = 1 ∨ d.2 = -1 := by omega
          rcases hd2_le with h2 | h2 | h2
          · left; exact Prod.ext hd1_eq h2
          · right; right; left; exact Prod.ext hd1_eq h2
          · right; right; right; exact Prod.ext hd1_eq h2
        · right; left; rfl
      rcases hcases with rfl | rfl | rfl | rfl
      · exact load_le_of_axis_line hn20000 v true
      · exact load_le_of_axis_line hn20000 v false
      · exact load_le_of_rising_line hn20000 v
      · exact load_le_of_falling_line hn20000 v

theorem certifiedPlan_load_le_gap_at {A n t : ℕ} (hA : 20000 ≤ A) (hn : A ≤ n) (v d : Point)
    (hd : d ∈ shortDirections A) :
    load (subdividedPlan ((stages fullLeaves).map (latticeStage n)) A eta0 n) v d t ≤
      2 - 2 * cShortGap := by
  obtain ⟨hsize, hprim, horient⟩ := mem_shortDirections_iff.mp hd
  have hdn : directionSize d ≤ n := hsize.trans hn
  have hn20000 : 20000 ≤ n := hA.trans hn
  have hplan_eq : ∀ d',
      load (subdividedPlan ((stages fullLeaves).map (latticeStage n)) A eta0 n) v d' t =
      load (certifiedPlan cutoff0 eta0 n) v d' t := fun _ => rfl
  rw [hplan_eq]
  by_cases hd3 : 3 ≤ directionSize d
  · exact certifiedPlan_load_le_gap_of_ge_three v d hprim hd3 hdn
  · by_cases hd2 : directionSize d = 2
    · exact certifiedPlan_load_le_gap_of_two (by omega) v d hprim hd2
    · have hd1 : directionSize d = 1 := by
        have hpos : 0 < directionSize d := by
          unfold directionSize
          rcases horient with h | rfl <;> omega
        omega
      unfold directionSize at hd1
      have hcases : d = (1, 0) ∨ d = (0, 1) ∨ d = (1, 1) ∨ d = (1, -1) := by
        rcases horient with h | rfl
        · have hd1_eq : d.1 = 1 := by omega
          have hd2_le : d.2 = 0 ∨ d.2 = 1 ∨ d.2 = -1 := by omega
          rcases hd2_le with h2 | h2 | h2
          · left; exact Prod.ext hd1_eq h2
          · right; right; left; exact Prod.ext hd1_eq h2
          · right; right; right; exact Prod.ext hd1_eq h2
        · right; left; rfl
      rcases hcases with rfl | rfl | rfl | rfl
      · exact load_le_of_axis_line hn20000 v true
      · exact load_le_of_axis_line hn20000 v false
      · exact load_le_of_rising_line hn20000 v
      · exact load_le_of_falling_line hn20000 v

private theorem eventually_shortSurvival_lower_at (A : ℕ) (hA : 20000 ≤ A) :
    ∃ c_short : ℝ, 0 < c_short ∧ c_short ≤ 1 ∧
      ∀ᶠ n : ℕ in atTop, ∀ t v,
        c_short ≤ (subdividedSchedule ((stages fullLeaves).map (latticeStage n)) A eta0 n).shortSurvival t v := by
  refine ⟨cShortGap ^ ((2 * A + 1) ^ 2), pow_pos cShortGap_pos _,
    pow_le_one₀ cShortGap_pos.le cShortGap_le_one, ?_⟩
  filter_upwards [eventually_ge_atTop A] with n hn t v
  exact subdividedSchedule_shortSurvival_lower
    ((stages fullLeaves).map (latticeStage n)) A (η := eta0) n t v
    cShortGap_pos cShortGap_le_one
    (latticeStages_density_nonneg _ n (stages_density_nonneg fullLeaves))
    (fun d hd => certifiedPlan_load_le_gap_at hA hn v d hd)

theorem eventually_certifiedSchedule_shortSurvival_lower :
    ∃ c_short : ℝ, 0 < c_short ∧ c_short ≤ 1 ∧
      ∀ᶠ n : ℕ in atTop, ∀ t v, c_short ≤ (certifiedSchedule cutoff0 eta0 n).shortSurvival t v :=
  eventually_shortSurvival_lower_at cutoff0 (by norm_num [cutoff0])

end NibbleShortSurvivalClosure

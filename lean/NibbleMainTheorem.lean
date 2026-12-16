import SubPoissonMomentClosures
import NibblePhiBounds
import MultiRoundFreedman
import GammaMinusOneTail
import RawNibbleTarget

/-! Sections 4.4–4.6 Main Theorem Assembly:
1. Conflict-deletion step characterization (`deleted_subset_conflicts`) and exact
   per-round Type A / Type B conditional expectation bound (`expected_new_conflicts_le`),
2. Discrete Gronwall cumulative error bound (`discrete_gronwall_sum_le`),
3. Assembly of good-event survival, raw count concentration, and Markov conflict-deletion
   into `RawNibbleTarget.successProbability sc R > 0` -> `GridDensityTarget.target sc.side`. -/

open GridLineSupports RawNibbleProcess RawNibbleLaw
open RawConflictDeletion (conflict mem_accepted_iff accepted_subset_raw)
open NibbleOverlapFactors SubPoissonMomentClosures NibblePhiBounds
open MultiRoundFreedman GammaMinusOneTail RawNibbleTarget
open scoped BigOperators

namespace NibbleMainTheorem

section ConflictDeletion

open scoped Classical in
noncomputable def typeAConflict (sc : Schedule) (t : ℕ) (s : State) (bits : Point → Bool) :
    Finset Point :=
  (drawn sc t s bits).filter fun w =>
    ∃ y ∈ s.raw, ∃ z ∈ drawn sc t s bits, w ≠ y ∧ w ≠ z ∧ y ≠ z ∧ det w y z = 0

open scoped Classical in
noncomputable def typeBConflict (sc : Schedule) (t : ℕ) (s : State) (bits : Point → Bool) :
    Finset Point :=
  (drawn sc t s bits).filter fun w =>
    ∃ z1 ∈ drawn sc t s bits, ∃ z2 ∈ drawn sc t s bits,
      w ≠ z1 ∧ z1 ≠ z2 ∧ z2 ≠ w ∧ det w z1 z2 = 0

open scoped Classical in
theorem conflict_advance_raw_iff (sc : Schedule) (t : ℕ) (s : State) (bits : Point → Bool)
    (harr : ∀ u ∈ s.raw, s.arrival u ≤ t) {w : Point} (hw : w ∈ s.raw) :
    conflict (advance sc t s bits).raw (advance sc t s bits).arrival w ↔
      conflict s.raw s.arrival w := by
  constructor
  · rintro ⟨y, hy, z, hz, hwy, hyz, hzw, hry, hrz, hdet⟩
    have hy_not : y ∉ drawn sc t s bits := by
      intro hyd
      have hy_arr : (advance sc t s bits).arrival y = t + 1 :=
        advance_arrival_of_drawn sc t s bits hyd
      have hw_arr : (advance sc t s bits).arrival w = s.arrival w :=
        advance_arrival_of_raw sc t s bits hw
      have := harr w hw
      omega
    have hz_not : z ∉ drawn sc t s bits := by
      intro hzd
      have hz_arr : (advance sc t s bits).arrival z = t + 1 :=
        advance_arrival_of_drawn sc t s bits hzd
      have hw_arr : (advance sc t s bits).arrival w = s.arrival w :=
        advance_arrival_of_raw sc t s bits hw
      have := harr w hw
      omega
    change y ∈ s.raw ∪ drawn sc t s bits at hy
    change z ∈ s.raw ∪ drawn sc t s bits at hz
    have hy_raw : y ∈ s.raw := (Finset.mem_union.mp hy).resolve_right hy_not
    have hz_raw : z ∈ s.raw := (Finset.mem_union.mp hz).resolve_right hz_not
    rw [advance_arrival_of_raw sc t s bits hy_raw,
      advance_arrival_of_raw sc t s bits hw] at hry
    rw [advance_arrival_of_raw sc t s bits hz_raw,
      advance_arrival_of_raw sc t s bits hw] at hrz
    exact ⟨y, hy_raw, z, hz_raw, hwy, hyz, hzw, hry, hrz, hdet⟩
  · rintro ⟨y, hy, z, hz, hwy, hyz, hzw, hry, hrz, hdet⟩
    refine ⟨y, advance_raw_subset sc t s bits hy, z, advance_raw_subset sc t s bits hz,
      hwy, hyz, hzw, ?_, ?_, hdet⟩
    · rwa [advance_arrival_of_raw sc t s bits hy, advance_arrival_of_raw sc t s bits hw]
    · rwa [advance_arrival_of_raw sc t s bits hz, advance_arrival_of_raw sc t s bits hw]

open scoped Classical in
theorem deleted_advance_subset (sc : Schedule) (t : ℕ) (s : State) (bits : Point → Bool)
    (harr : ∀ u ∈ s.raw, s.arrival u ≤ t) :
    ((advance sc t s bits).raw \ retained (advance sc t s bits)) ⊆
      (s.raw \ retained s) ∪ typeAConflict sc t s bits ∪ typeBConflict sc t s bits := by
  intro w hw
  rw [Finset.mem_sdiff, retained, mem_accepted_iff] at hw
  rcases hw with ⟨hw_adv, hw_not⟩
  have hw_conf : conflict (advance sc t s bits).raw (advance sc t s bits).arrival w := by
    by_contra hnc
    exact hw_not ⟨hw_adv, hnc⟩
  change w ∈ s.raw ∪ drawn sc t s bits at hw_adv
  rcases Finset.mem_union.mp hw_adv with hw_raw | hw_drawn
  · have hcw : conflict s.raw s.arrival w :=
      (conflict_advance_raw_iff sc t s bits harr hw_raw).mp hw_conf
    have hmem : w ∈ s.raw \ retained s := by
      rw [Finset.mem_sdiff, retained, mem_accepted_iff]
      exact ⟨hw_raw, fun h => h.2 hcw⟩
    exact Finset.mem_union_left _ (Finset.mem_union_left _ hmem)
  · have hw_cand : w ∈ candidates sc t s := (Finset.mem_filter.mp hw_drawn).1
    have hw_open : OpenFlipWitness.IsOpen (s.raw : Set Point) w :=
      ((mem_candidates_iff sc t s w).mp hw_cand).2.2
    rcases hw_conf with ⟨y, hy, z, hz, hwy, hyz, hzw, _, _, hdet⟩
    change y ∈ s.raw ∪ drawn sc t s bits at hy
    change z ∈ s.raw ∪ drawn sc t s bits at hz
    rcases Finset.mem_union.mp hy with hy_r | hy_d <;>
      rcases Finset.mem_union.mp hz with hz_r | hz_d
    · exfalso
      exact hw_open.2 y hy_r z hz_r hyz hdet
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨hw_drawn, y, hy_r, z, hz_d, hwy, hzw.symm, hyz, hdet⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨hw_drawn, z, hz_r, y, hy_d, hzw.symm, hwy, hyz.symm, by
          change RawConflictDeletion.det w y z = 0 at hdet
          unfold RawConflictDeletion.det at hdet
          unfold GridLineSupports.det
          linarith⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨hw_drawn, y, hy_d, z, hz_d, hwy, hyz, hzw, hdet⟩)

open scoped Classical in
theorem deleted_card_step_le (sc : Schedule) (t : ℕ) (s : State) (bits : Point → Bool)
    (harr : ∀ u ∈ s.raw, s.arrival u ≤ t) :
    ((advance sc t s bits).raw \ retained (advance sc t s bits)).card ≤
      (s.raw \ retained s).card +
        (typeAConflict sc t s bits).card +
        (typeBConflict sc t s bits).card := by
  refine (Finset.card_le_card (deleted_advance_subset sc t s bits harr)).trans ?_
  calc
    ((s.raw \ retained s) ∪ typeAConflict sc t s bits ∪ typeBConflict sc t s bits).card
        ≤ ((s.raw \ retained s) ∪ typeAConflict sc t s bits).card +
            (typeBConflict sc t s bits).card := Finset.card_union_le _ _
    _ ≤ (s.raw \ retained s).card + (typeAConflict sc t s bits).card +
          (typeBConflict sc t s bits).card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _

open scoped Classical in
theorem prob_drawn_pair_eq (sc : Schedule) (t : ℕ) (s : State) {w z : Point}
    (hw : w ∈ candidates sc t s) (hz : z ∈ candidates sc t s) (hwz : w ≠ z) :
    (∑ bits : sc.grid → Bool, roundLaw sc t s bits *
        (if w ∈ drawn sc t s (liftBits sc.grid bits) ∧
            z ∈ drawn sc t s (liftBits sc.grid bits) then (1 : ℝ) else 0)) =
      sampling sc t s w * sampling sc t s z := by
  let wg : sc.grid := ⟨w, ((mem_candidates_iff sc t s w).mp hw).1⟩
  let zg : sc.grid := ⟨z, ((mem_candidates_iff sc t s z).mp hz).1⟩
  have hwg : wg ≠ zg := fun h => hwz (congrArg Subtype.val h)
  have hev : ∀ bits : sc.grid → Bool,
      (w ∈ drawn sc t s (liftBits sc.grid bits) ∧ z ∈ drawn sc t s (liftBits sc.grid bits)) ↔
        (∀ i ∈ ({wg, zg} : Finset sc.grid), bits i = true) ∧
        (∀ i ∈ (∅ : Finset sc.grid), bits i = false) := by
    intro bits
    have hw_iff : w ∈ drawn sc t s (liftBits sc.grid bits) ↔ bits wg = true := by
      simp only [drawn, Finset.mem_filter, hw, true_and]
      exact show liftBits sc.grid bits wg.val = true ↔ bits wg = true by
        rw [liftBits_at]
    have hz_iff : z ∈ drawn sc t s (liftBits sc.grid bits) ↔ bits zg = true := by
      simp only [drawn, Finset.mem_filter, hz, true_and]
      exact show liftBits sc.grid bits zg.val = true ↔ bits zg = true by
        rw [liftBits_at]
    rw [hw_iff, hz_iff]
    simp [Finset.mem_insert, Finset.mem_singleton]
  have hrw : (∑ bits : sc.grid → Bool, roundLaw sc t s bits *
        (if w ∈ drawn sc t s (liftBits sc.grid bits) ∧
            z ∈ drawn sc t s (liftBits sc.grid bits) then (1 : ℝ) else 0)) =
      ∑ bits : sc.grid → Bool,
        if (∀ i ∈ ({wg, zg} : Finset sc.grid), bits i = true) ∧
            (∀ i ∈ (∅ : Finset sc.grid), bits i = false)
        then PrefixBernoulli.law (fun u : sc.grid => sampling sc t s u.val) bits else 0 := by
    refine Finset.sum_congr rfl fun bits _ => ?_
    unfold roundLaw
    split_ifs
    · ring
    · exfalso; simp_all
    · exfalso; simp_all
    · ring
  rw [hrw, include_avoid_cylinder _ {wg, zg} ∅ (Finset.disjoint_empty_right _)]
  simp [Finset.prod_pair hwg, wg, zg]

open scoped Classical in
theorem prob_drawn_triple_eq (sc : Schedule) (t : ℕ) (s : State) {w z1 z2 : Point}
    (hw : w ∈ candidates sc t s) (hz1 : z1 ∈ candidates sc t s) (hz2 : z2 ∈ candidates sc t s)
    (h1 : w ≠ z1) (h2 : z1 ≠ z2) (h3 : z2 ≠ w) :
    (∑ bits : sc.grid → Bool, roundLaw sc t s bits *
        (if w ∈ drawn sc t s (liftBits sc.grid bits) ∧
            z1 ∈ drawn sc t s (liftBits sc.grid bits) ∧
            z2 ∈ drawn sc t s (liftBits sc.grid bits) then (1 : ℝ) else 0)) =
      sampling sc t s w * sampling sc t s z1 * sampling sc t s z2 := by
  let wg : sc.grid := ⟨w, ((mem_candidates_iff sc t s w).mp hw).1⟩
  let z1g : sc.grid := ⟨z1, ((mem_candidates_iff sc t s z1).mp hz1).1⟩
  let z2g : sc.grid := ⟨z2, ((mem_candidates_iff sc t s z2).mp hz2).1⟩
  have hw1 : wg ≠ z1g := fun h => h1 (congrArg Subtype.val h)
  have h12 : z1g ≠ z2g := fun h => h2 (congrArg Subtype.val h)
  have hw2 : wg ≠ z2g := fun h => h3.symm (congrArg Subtype.val h)
  have hnot : wg ∉ ({z1g, z2g} : Finset sc.grid) := by simp [hw1, hw2]
  have hev : ∀ bits : sc.grid → Bool,
      (w ∈ drawn sc t s (liftBits sc.grid bits) ∧
          z1 ∈ drawn sc t s (liftBits sc.grid bits) ∧
          z2 ∈ drawn sc t s (liftBits sc.grid bits)) ↔
        (∀ i ∈ ({wg, z1g, z2g} : Finset sc.grid), bits i = true) ∧
        (∀ i ∈ (∅ : Finset sc.grid), bits i = false) := by
    intro bits
    have hw_iff : w ∈ drawn sc t s (liftBits sc.grid bits) ↔ bits wg = true := by
      simp only [drawn, Finset.mem_filter, hw, true_and]
      exact show liftBits sc.grid bits wg.val = true ↔ bits wg = true by
        rw [liftBits_at]
    have hz1_iff : z1 ∈ drawn sc t s (liftBits sc.grid bits) ↔ bits z1g = true := by
      simp only [drawn, Finset.mem_filter, hz1, true_and]
      exact show liftBits sc.grid bits z1g.val = true ↔ bits z1g = true by
        rw [liftBits_at]
    have hz2_iff : z2 ∈ drawn sc t s (liftBits sc.grid bits) ↔ bits z2g = true := by
      simp only [drawn, Finset.mem_filter, hz2, true_and]
      exact show liftBits sc.grid bits z2g.val = true ↔ bits z2g = true by
        rw [liftBits_at]
    rw [hw_iff, hz1_iff, hz2_iff]
    simp [Finset.mem_insert, Finset.mem_singleton]
  have hrw : (∑ bits : sc.grid → Bool, roundLaw sc t s bits *
        (if w ∈ drawn sc t s (liftBits sc.grid bits) ∧
            z1 ∈ drawn sc t s (liftBits sc.grid bits) ∧
            z2 ∈ drawn sc t s (liftBits sc.grid bits) then (1 : ℝ) else 0)) =
      ∑ bits : sc.grid → Bool,
        if (∀ i ∈ ({wg, z1g, z2g} : Finset sc.grid), bits i = true) ∧
            (∀ i ∈ (∅ : Finset sc.grid), bits i = false)
        then PrefixBernoulli.law (fun u : sc.grid => sampling sc t s u.val) bits else 0 := by
    refine Finset.sum_congr rfl fun bits _ => ?_
    unfold roundLaw
    split_ifs
    · ring
    · exfalso; simp_all
    · exfalso; simp_all
    · ring
  rw [hrw, include_avoid_cylinder _ {wg, z1g, z2g} ∅ (Finset.disjoint_empty_right _)]
  simp [Finset.prod_insert hnot, Finset.prod_pair h12, wg, z1g, z2g, mul_assoc]

open scoped Classical in
theorem expected_new_conflicts_le (sc : Schedule) (t : ℕ) (s : State)
    (hinc : 0 ≤ sc.increment t) (hshort : ∀ v, 0 ≤ sc.shortSurvival t v)
    (hlong : ∀ v, 0 ≤ s.longSurvival v)
    (harr : ∀ u ∈ s.raw, s.arrival u ≤ t) :
    (∑ bits : sc.grid → Bool, roundLaw sc t s bits *
        (((transition sc t s bits).raw \ retained (transition sc t s bits)).card : ℝ)) ≤
      ((s.raw \ retained s).card : ℝ) +
        (∑ w ∈ candidates sc t s, ∑ z ∈ (candidates sc t s).filter (fun z =>
            w ≠ z ∧ ∃ y ∈ s.raw, w ≠ y ∧ y ≠ z ∧ det w y z = 0),
          sampling sc t s w * sampling sc t s z) +
        (∑ w ∈ candidates sc t s, ∑ z1 ∈ (candidates sc t s).filter (fun z1 => w ≠ z1),
          ∑ z2 ∈ (candidates sc t s).filter (fun z2 => z1 ≠ z2 ∧ z2 ≠ w ∧ det w z1 z2 = 0),
            sampling sc t s w * sampling sc t s z1 * sampling sc t s z2) := by
  let A_set : Point → Finset Point := fun w =>
    (candidates sc t s).filter fun z => w ≠ z ∧ ∃ y ∈ s.raw, w ≠ y ∧ y ≠ z ∧ det w y z = 0
  let B_set1 : Point → Finset Point := fun w =>
    (candidates sc t s).filter fun z1 => w ≠ z1
  let B_set2 : Point → Point → Finset Point := fun w z1 =>
    (candidates sc t s).filter fun z2 => z1 ≠ z2 ∧ z2 ≠ w ∧ det w z1 z2 = 0
  have hpoint : ∀ bits : sc.grid → Bool,
      (((transition sc t s bits).raw \ retained (transition sc t s bits)).card : ℝ) ≤
        ((s.raw \ retained s).card : ℝ) +
          (∑ w ∈ candidates sc t s, ∑ z ∈ A_set w,
            if w ∈ drawn sc t s (liftBits sc.grid bits) ∧
                z ∈ drawn sc t s (liftBits sc.grid bits) then (1 : ℝ) else 0) +
          (∑ w ∈ candidates sc t s, ∑ z1 ∈ B_set1 w, ∑ z2 ∈ B_set2 w z1,
            if w ∈ drawn sc t s (liftBits sc.grid bits) ∧
                z1 ∈ drawn sc t s (liftBits sc.grid bits) ∧
                z2 ∈ drawn sc t s (liftBits sc.grid bits) then (1 : ℝ) else 0) := by
    intro bits
    have hcard_nat := deleted_card_step_le sc t s (liftBits sc.grid bits) harr
    have hcardR : (((transition sc t s bits).raw \ retained (transition sc t s bits)).card : ℝ) ≤
        ((s.raw \ retained s).card : ℝ) +
          ((typeAConflict sc t s (liftBits sc.grid bits)).card : ℝ) +
          ((typeBConflict sc t s (liftBits sc.grid bits)).card : ℝ) := by
      exact_mod_cast hcard_nat
    have hA_le : ((typeAConflict sc t s (liftBits sc.grid bits)).card : ℝ) ≤
        ∑ w ∈ candidates sc t s, ∑ z ∈ A_set w,
          if w ∈ drawn sc t s (liftBits sc.grid bits) ∧
              z ∈ drawn sc t s (liftBits sc.grid bits) then (1 : ℝ) else 0 := by
      rw [show ((typeAConflict sc t s (liftBits sc.grid bits)).card : ℝ) =
          ∑ w ∈ candidates sc t s,
            if w ∈ typeAConflict sc t s (liftBits sc.grid bits) then (1 : ℝ) else 0 by
        rw [Finset.sum_boole]
        have hsub : (candidates sc t s).filter (· ∈ typeAConflict sc t s (liftBits sc.grid bits)) =
            typeAConflict sc t s (liftBits sc.grid bits) := by
          rw [Finset.filter_mem_eq_inter]
          exact Finset.inter_eq_right.mpr
            ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
        rw [hsub]]
      refine Finset.sum_le_sum fun w _ => ?_
      by_cases hwA : w ∈ typeAConflict sc t s (liftBits sc.grid bits)
      · simp only [hwA, ↓reduceIte]
        have hmem := Finset.mem_filter.mp hwA
        rcases hmem.2 with ⟨y, hy_r, z, hz_d, hwy, hwz, hyz, hdet⟩
        have hz_cand : z ∈ A_set w := Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hz_d).1, hwz, y, hy_r, hwy, hyz, hdet⟩
        have hpair1 : (if w ∈ drawn sc t s (liftBits sc.grid bits) ∧
            z ∈ drawn sc t s (liftBits sc.grid bits) then (1 : ℝ) else 0) = 1 := by
          simp [hmem.1, hz_d]
        exact hpair1.symm.trans_le (Finset.single_le_sum (f := fun z' =>
          if w ∈ drawn sc t s (liftBits sc.grid bits) ∧
              z' ∈ drawn sc t s (liftBits sc.grid bits) then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) hz_cand)
      · simp only [hwA, ↓reduceIte]
        exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have hB_le : ((typeBConflict sc t s (liftBits sc.grid bits)).card : ℝ) ≤
        ∑ w ∈ candidates sc t s, ∑ z1 ∈ B_set1 w, ∑ z2 ∈ B_set2 w z1,
          if w ∈ drawn sc t s (liftBits sc.grid bits) ∧
              z1 ∈ drawn sc t s (liftBits sc.grid bits) ∧
              z2 ∈ drawn sc t s (liftBits sc.grid bits) then (1 : ℝ) else 0 := by
      rw [show ((typeBConflict sc t s (liftBits sc.grid bits)).card : ℝ) =
          ∑ w ∈ candidates sc t s,
            if w ∈ typeBConflict sc t s (liftBits sc.grid bits) then (1 : ℝ) else 0 by
        rw [Finset.sum_boole]
        have hsub : (candidates sc t s).filter (· ∈ typeBConflict sc t s (liftBits sc.grid bits)) =
            typeBConflict sc t s (liftBits sc.grid bits) := by
          rw [Finset.filter_mem_eq_inter]
          exact Finset.inter_eq_right.mpr
            ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
        rw [hsub]]
      refine Finset.sum_le_sum fun w _ => ?_
      by_cases hwB : w ∈ typeBConflict sc t s (liftBits sc.grid bits)
      · simp only [hwB, ↓reduceIte]
        have hmem := Finset.mem_filter.mp hwB
        rcases hmem.2 with ⟨z1, hz1_d, z2, hz2_d, hwz1, hz1z2, hz2w, hdet⟩
        have hz1_c : z1 ∈ B_set1 w := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz1_d).1, hwz1⟩
        have hz2_c : z2 ∈ B_set2 w z1 :=
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz2_d).1, hz1z2, hz2w, hdet⟩
        have htr1 : (if w ∈ drawn sc t s (liftBits sc.grid bits) ∧
            z1 ∈ drawn sc t s (liftBits sc.grid bits) ∧
            z2 ∈ drawn sc t s (liftBits sc.grid bits) then (1 : ℝ) else 0) = 1 := by
          simp [hmem.1, hz1_d, hz2_d]
        have hle2 : (1 : ℝ) ≤ ∑ z2' ∈ B_set2 w z1,
            if w ∈ drawn sc t s (liftBits sc.grid bits) ∧
                z1 ∈ drawn sc t s (liftBits sc.grid bits) ∧
                z2' ∈ drawn sc t s (liftBits sc.grid bits) then (1 : ℝ) else 0 :=
          htr1.symm.trans_le (Finset.single_le_sum (f := fun z2' =>
            if w ∈ drawn sc t s (liftBits sc.grid bits) ∧
                z1 ∈ drawn sc t s (liftBits sc.grid bits) ∧
                z2' ∈ drawn sc t s (liftBits sc.grid bits) then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) hz2_c)
        exact hle2.trans (Finset.single_le_sum (f := fun z1' => ∑ z2' ∈ B_set2 w z1',
          if w ∈ drawn sc t s (liftBits sc.grid bits) ∧
              z1' ∈ drawn sc t s (liftBits sc.grid bits) ∧
              z2' ∈ drawn sc t s (liftBits sc.grid bits) then (1 : ℝ) else 0)
          (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) hz1_c)
      · simp only [hwB, ↓reduceIte]
        exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    linarith
  have hlaw_nn : ∀ bits, 0 ≤ roundLaw sc t s bits :=
    fun bits => roundLaw_nonneg sc t s bits hinc hshort hlong
  have hsum := Finset.sum_le_sum fun bits (_ : bits ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hpoint bits) (hlaw_nn bits)
  have hrhs_eq :
      (∑ bits : sc.grid → Bool, roundLaw sc t s bits *
        (((s.raw \ retained s).card : ℝ) +
          (∑ w ∈ candidates sc t s, ∑ z ∈ A_set w,
            if w ∈ drawn sc t s (liftBits sc.grid bits) ∧
                z ∈ drawn sc t s (liftBits sc.grid bits) then (1 : ℝ) else 0) +
          (∑ w ∈ candidates sc t s, ∑ z1 ∈ B_set1 w, ∑ z2 ∈ B_set2 w z1,
            if w ∈ drawn sc t s (liftBits sc.grid bits) ∧
                z1 ∈ drawn sc t s (liftBits sc.grid bits) ∧
                z2 ∈ drawn sc t s (liftBits sc.grid bits) then (1 : ℝ) else 0))) =
      ((s.raw \ retained s).card : ℝ) +
        (∑ w ∈ candidates sc t s, ∑ z ∈ A_set w, sampling sc t s w * sampling sc t s z) +
        (∑ w ∈ candidates sc t s, ∑ z1 ∈ B_set1 w, ∑ z2 ∈ B_set2 w z1,
          sampling sc t s w * sampling sc t s z1 * sampling sc t s z2) := by
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    · congr 1
      · rw [← Finset.sum_mul, roundLaw_sum sc t s, one_mul]
      · simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w hw => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z hz => ?_
        have hzc := (Finset.mem_filter.mp hz).1
        have hwz := (Finset.mem_filter.mp hz).2.1
        exact prob_drawn_pair_eq sc t s hw hzc hwz
    · simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z1 hz1 => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z2 hz2 => ?_
      have hz1c := (Finset.mem_filter.mp hz1).1
      have hwz1 := (Finset.mem_filter.mp hz1).2
      have hz2c := (Finset.mem_filter.mp hz2).1
      have hz12 := (Finset.mem_filter.mp hz2).2.1
      have hz2w := (Finset.mem_filter.mp hz2).2.2.1
      exact prob_drawn_triple_eq sc t s hw hz1c hz2c hwz1 hz12 hz2w
  exact hsum.trans_eq hrhs_eq

end ConflictDeletion

section DiscreteGronwall

theorem discrete_gronwall_sum_le (Δρ : ℕ → ℝ) (q : ℕ) {e0 C : ℝ}
    (_hΔ : ∀ r < q, 0 ≤ Δρ r) (he0 : 0 ≤ e0) (_hC : 0 ≤ C) :
    let Λ : ℕ → ℝ := fun r => ∑ j ∈ Finset.range r, Δρ j
    (∑ r ∈ Finset.range q, e0 * Real.exp (C * Λ r) * (C * Δρ r)) ≤
      e0 * (Real.exp (C * Λ q) - 1) := by
  intro Λ
  have hterm : ∀ r ∈ Finset.range q,
      e0 * Real.exp (C * Λ r) * (C * Δρ r) ≤
        e0 * Real.exp (C * Λ (r + 1)) - e0 * Real.exp (C * Λ r) := by
    intro r hr
    have hstep : Λ (r + 1) = Λ r + Δρ r := Finset.sum_range_succ Δρ r
    have hexp : 1 + C * Δρ r ≤ Real.exp (C * Δρ r) := by
      linarith [Real.add_one_le_exp (C * Δρ r)]
    have h1 : C * Δρ r ≤ Real.exp (C * Δρ r) - 1 := by linarith
    have hprod : Real.exp (C * Λ (r + 1)) = Real.exp (C * Λ r) * Real.exp (C * Δρ r) := by
      rw [hstep, mul_add, Real.exp_add]
    calc
      e0 * Real.exp (C * Λ r) * (C * Δρ r)
          ≤ e0 * Real.exp (C * Λ r) * (Real.exp (C * Δρ r) - 1) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg he0 (Real.exp_nonneg _))
      _ = e0 * (Real.exp (C * Λ r) * Real.exp (C * Δρ r)) - e0 * Real.exp (C * Λ r) := by ring
      _ = e0 * Real.exp (C * Λ (r + 1)) - e0 * Real.exp (C * Λ r) := by rw [hprod]
  have htele :
      (∑ r ∈ Finset.range q, (e0 * Real.exp (C * Λ (r + 1)) - e0 * Real.exp (C * Λ r))) =
        e0 * Real.exp (C * Λ q) - e0 * Real.exp (C * Λ 0) :=
    Finset.sum_range_sub (fun r => e0 * Real.exp (C * Λ r)) q
  have h0 : Λ 0 = 0 := by simp [Λ]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [htele, h0, mul_zero, Real.exp_zero, mul_one]
  exact le_of_eq (by ring)

end DiscreteGronwall

section MainTargetAssembly

open scoped Classical in
/-- Markov inequality for a non-negative `State` function under `expectationFrom`. -/
theorem expectationFrom_markov (sc : Schedule) (f : State → ℝ) (good : State → Prop)
    (R : ℕ) {threshold : ℝ}
    (hinc : ∀ r < R, 0 ≤ sc.increment r)
    (hshort : ∀ r < R, ∀ v, 0 ≤ sc.shortSurvival r v)
    (hf_nn : ∀ s, 0 ≤ f s) (hthresh : 0 < threshold) :
    expectationFrom sc (fun out =>
        if good out ∧ threshold ≤ f out then (1 : ℝ) else 0) R 0 initial ≤
      expectationFrom sc (fun out => if good out then f out else 0) R 0 initial / threshold := by
  have hpoint : ∀ out : State,
      (if good out ∧ threshold ≤ f out then (1 : ℝ) else 0) ≤
        (if good out then f out else 0) / threshold := by
    intro out
    by_cases hg : good out <;> by_cases hf : threshold ≤ f out <;> simp [hg, hf]
    · exact (one_le_div hthresh).mpr hf
    · exact div_nonneg (hf_nn out) hthresh.le
  have hle := expectationFrom_le_of_le sc _ _ R 0 initial
    (fun r _ hr => hinc r (by omega)) (fun r _ hr v => hshort r (by omega) v)
    (fun _ => zero_le_one) hpoint
  have hdiv :
      expectationFrom sc (fun out => (if good out then f out else 0) / threshold) R 0 initial =
        expectationFrom sc (fun out => if good out then f out else 0) R 0 initial / threshold := by
    simp_rw [div_eq_mul_inv, mul_comm _ threshold⁻¹]
    rw [expectationFrom_const_mul, mul_comm]
  rwa [hdiv] at hle

open scoped Classical in
/-- Section 4.6 Main Theorem Assembly:
Combines good-event survival probability (`≥ 1 - pBad`), raw cardinality concentration on `good`
(`≥ (1 - δ₁) * (144193 / 96000) * n`), and Markov conflict-deletion (`≤ δ₃ * n` outside prob `δ₂ / δ₃`)
to deduce `0 < RawNibbleTarget.successProbability sc R` and hence `GridDensityTarget.target sc.side`. -/
theorem grid_target_of_nibble_estimates (sc : Schedule) (R : ℕ)
    (good : State → Prop) (pBad δ₁ δ₂ δ₃ : ℝ)
    (hgrid : sc.grid = RawNibbleTarget.grid sc.side)
    (hinc : ∀ t, 0 ≤ sc.increment t) (hshort : ∀ t v, 0 ≤ sc.shortSurvival t v)
    (hside : 0 < sc.side)
    (hprob_good : 1 - pBad ≤ expectationFrom sc (fun s => if good s then (1 : ℝ) else 0) R 0 initial)
    (hraw_good : ∀ out : State, good out →
      (1 - δ₁) * (144193 / 96000 : ℝ) * sc.side ≤ (out.raw.card : ℝ))
    (hdel_expect : expectationFrom sc
        (fun out => if good out then ((out.raw \ retained out).card : ℝ) else 0) R 0 initial ≤
      δ₂ * sc.side)
    (hδ₃ : 0 < δ₃)
    (hmargin : δ₁ * (144193 / 96000 : ℝ) + δ₃ ≤ 49 / 96000)
    (hprob_pos : pBad + δ₂ / δ₃ < 1) :
    GridDensityTarget.target sc.side := by
  have hn_pos : (0 : ℝ) < sc.side := by exact_mod_cast hside
  have hthresh_pos : 0 < δ₃ * (sc.side : ℝ) := mul_pos hδ₃ hn_pos
  have hmarkov := expectationFrom_markov sc
    (fun out => ((out.raw \ retained out).card : ℝ)) good R
    (fun r _ => hinc r) (fun r _ v => hshort r v)
    (fun out => Nat.cast_nonneg _) hthresh_pos
  have hmarkov_le :
      expectationFrom sc (fun out =>
          if good out ∧ δ₃ * (sc.side : ℝ) ≤ ((out.raw \ retained out).card : ℝ)
          then (1 : ℝ) else 0) R 0 initial ≤
        δ₂ / δ₃ := by
    refine hmarkov.trans ?_
    have h1 : expectationFrom sc
          (fun out => if good out then ((out.raw \ retained out).card : ℝ) else 0) R 0 initial /
          (δ₃ * (sc.side : ℝ)) ≤
        (δ₂ * sc.side) / (δ₃ * sc.side) :=
      div_le_div_of_nonneg_right hdel_expect hthresh_pos.le
    refine h1.trans_eq ?_
    field_simp [hn_pos.ne']
  have hpoint_succ : ∀ out : State,
      (if good out then (1 : ℝ) else 0) -
        (if good out ∧ δ₃ * (sc.side : ℝ) ≤ ((out.raw \ retained out).card : ℝ)
          then (1 : ℝ) else 0) ≤
      (if 3003 * sc.side ≤ 2000 * (retained out).card then (1 : ℝ) else 0) := by
    intro out
    by_cases hg : good out
    · by_cases hdel : δ₃ * (sc.side : ℝ) ≤ ((out.raw \ retained out).card : ℝ)
      · simp only [hg, hdel, and_self, ↓reduceIte, sub_self]
        split_ifs <;> norm_num
      · simp only [hg, hdel, and_false, ↓reduceIte, sub_zero]
        have hdel_lt : ((out.raw \ retained out).card : ℝ) < δ₃ * (sc.side : ℝ) := lt_of_not_ge hdel
        have hsplit : (retained out).card + (out.raw \ retained out).card = out.raw.card := by
          rw [add_comm]
          exact Finset.card_sdiff_add_card_eq_card (accepted_subset_raw out.raw out.arrival)
        have hsplitR : ((retained out).card : ℝ) + ((out.raw \ retained out).card : ℝ) =
            (out.raw.card : ℝ) := by
          exact_mod_cast hsplit
        have hraw_lb := hraw_good out hg
        have hret_lb : (3003 : ℝ) * sc.side ≤ 2000 * ((retained out).card : ℝ) := by
          nlinarith [hn_pos, hmargin]
        have hret_nat : 3003 * sc.side ≤ 2000 * (retained out).card := by
          exact_mod_cast hret_lb
        simp [hret_nat]
    · simp only [hg, false_and, ↓reduceIte, sub_zero]
      split_ifs <;> norm_num
  have hsub_exp :
      expectationFrom sc (fun out => if good out then (1 : ℝ) else 0) R 0 initial -
        expectationFrom sc (fun out =>
          if good out ∧ δ₃ * (sc.side : ℝ) ≤ ((out.raw \ retained out).card : ℝ)
          then (1 : ℝ) else 0) R 0 initial =
      expectationFrom sc (fun out =>
        (if good out then (1 : ℝ) else 0) -
          (if good out ∧ δ₃ * (sc.side : ℝ) ≤ ((out.raw \ retained out).card : ℝ)
            then (1 : ℝ) else 0)) R 0 initial := by
    simp_rw [sub_eq_add_neg, expectationFrom_add]
    have hneg : expectationFrom sc (fun out =>
          -(if good out ∧ δ₃ * (sc.side : ℝ) ≤ ((out.raw \ retained out).card : ℝ)
            then (1 : ℝ) else 0)) R 0 initial =
        -expectationFrom sc (fun out =>
          if good out ∧ δ₃ * (sc.side : ℝ) ≤ ((out.raw \ retained out).card : ℝ)
          then (1 : ℝ) else 0) R 0 initial := by
      have hfn : (fun out : State =>
            -(if good out ∧ δ₃ * (sc.side : ℝ) ≤ ((out.raw \ retained out).card : ℝ)
              then (1 : ℝ) else 0)) =
          fun out => (-1 : ℝ) *
            (if good out ∧ δ₃ * (sc.side : ℝ) ≤ ((out.raw \ retained out).card : ℝ)
              then (1 : ℝ) else 0) := by
        funext out; ring
      rw [hfn, expectationFrom_const_mul]
      ring
    rw [hneg]
  have hle_exp := expectationFrom_le_of_le sc _ _ R 0 initial
    (fun r _ _ => hinc r) (fun r _ _ v => hshort r v) (fun _ => zero_le_one) hpoint_succ
  have hprob : 0 < RawNibbleTarget.successProbability sc R := by
    change 0 < expectationFrom sc (fun s =>
      if 3003 * sc.side ≤ 2000 * (retained s).card then (1 : ℝ) else 0) R 0 initial
    linarith [hprob_good, hmarkov_le, hsub_exp, hle_exp, hprob_pos]
  exact RawNibbleTarget.grid_target_of_success_pos sc R hgrid hinc hshort hprob

end MainTargetAssembly

end NibbleMainTheorem

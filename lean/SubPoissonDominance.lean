import RawNibbleLaw
import RawNibbleOverlap
import Mathlib.Tactic.Positivity

/-! Lemma 4.1: Exact supermartingale sub-Poisson upper-dominance for the raw
open-set nibble process. -/

open GridLineSupports RawNibbleProcess RawNibbleLaw RawNibbleOverlap
open NibbleOverlapFactors
open scoped BigOperators

namespace SubPoissonDominance

noncomputable def liftGrid (grid A : Finset Point) : Finset grid :=
  Finset.univ.filter fun w : grid => w.val ∈ A

theorem mem_liftGrid (grid A : Finset Point) (w : grid) :
    w ∈ liftGrid grid A ↔ w.val ∈ A := by
  simp [liftGrid]

theorem prod_liftGrid (grid A : Finset Point) (hA : A ⊆ grid) (f : Point → ℝ) :
    (∏ w ∈ liftGrid grid A, f w.val) = ∏ v ∈ A, f v := by
  refine Finset.prod_bij (fun w _ => w.val) ?_ ?_ ?_ ?_
  · intro w hw
    exact (mem_liftGrid grid A w).mp hw
  · intro w₁ _ w₂ _ h
    exact Subtype.ext h
  · intro v hv
    exact ⟨⟨v, hA hv⟩, (mem_liftGrid grid A _).mpr hv, rfl⟩
  · intro _ _
    rfl

theorem mem_unions_iff {ι : Type*} [DecidableEq ι] (sets : List (Finset ι)) (a : ι) :
    a ∈ unions sets ↔ ∃ f ∈ sets, a ∈ f := by
  induction sets with
  | nil => simp [unions]
  | cons f tail ih =>
    simp only [unions, Finset.mem_union, List.mem_cons]
    rw [ih]
    constructor
    · rintro (h | h)
      · rcases h with ⟨g, hg, ha⟩
        exact ⟨g, Or.inr hg, ha⟩
      · exact ⟨f, Or.inl rfl, h⟩
    · rintro ⟨g, rfl | hg, ha⟩
      · exact Or.inr ha
      · exact Or.inl ⟨g, hg, ha⟩

theorem list_map_toList_prod {α : Type*} (s : Finset α) (f : α → ℝ) :
    (s.toList.map f).prod = ∏ x ∈ s, f x := by
  rw [← Multiset.prod_coe]
  change (Multiset.map f (s.toList : Multiset α)).prod = _
  rw [Finset.coe_toList]
  rfl

noncomputable def roundBlockerSets (sc : Schedule) (t : ℕ) (s : State)
    (openSet : Finset Point) : List (Finset sc.grid) :=
  openSet.toList.map fun x => liftGrid sc.grid (longBlockers sc t s x)

noncomputable def roundOverlapCost (sc : Schedule) (t : ℕ) (s : State)
    (takeSet openSet : Finset Point) : ℝ :=
  overlapCost (fun w : sc.grid => sampling sc t s w.val)
    (liftGrid sc.grid takeSet) (roundBlockerSets sc t s openSet)

theorem longBlockers_subset_grid (sc : Schedule) (t : ℕ) (s : State) (x : Point) :
    longBlockers sc t s x ⊆ sc.grid := by
  classical
  intro w hw
  have hcand : w ∈ candidates sc t s := (Finset.mem_filter.mp hw).1
  exact ((mem_candidates_iff sc t s w).mp hcand).1

theorem transition_longSurvival_eq_mul_survivalProduct (sc : Schedule) (t : ℕ) (s : State)
    (bits : sc.grid → Bool) (x : Point) :
    (transition sc t s bits).longSurvival x =
      s.longSurvival x *
        survivalProduct (fun w : sc.grid => sampling sc t s w.val)
          (liftGrid sc.grid (longBlockers sc t s x)) := by
  change nextLongSurvival sc t s x = _
  rw [nextLongSurvival, survivalProduct,
    prod_liftGrid sc.grid (longBlockers sc t s x) (longBlockers_subset_grid sc t s x)
      (fun w => 1 - sampling sc t s w)]

open scoped Classical in
/-- Single-round sub-Poisson supermartingale step for Lemma 4.1.
Taking `takeSet` in round `t` and keeping `openSet` open after round `t`
cancels the long-line survival factors of `openSet` and shifts the
reciprocal long-line product onto `takeSet ∪ openSet`. -/
theorem step_upper (sc : Schedule) (t : ℕ) (s : State)
    (takeSet openSet : Finset Point) (C0 : ℝ)
    (hC0 : 0 < C0) (hside : 0 < sc.side) (hinc : 0 ≤ sc.increment t)
    (hshort : ∀ v, 0 < sc.shortSurvival t v)
    (hshortCap : ∀ u ∈ takeSet, C0⁻¹ ≤ sc.shortSurvival t u)
    (hlong : ∀ v, 0 < s.longSurvival v)
    (hcap : ∀ w : sc.grid, sampling sc t s w.val ≤ 1 / 2) :
    (∑ bits : sc.grid → Bool,
      roundLaw sc t s bits *
        ((if takeSet ⊆ drawn sc t s (liftBits sc.grid bits) ∧
            ∀ x ∈ openSet, OpenFlipWitness.IsOpen ((transition sc t s bits).raw : Set Point) x
          then (1 : ℝ) else 0) *
          (∏ x ∈ openSet, ((transition sc t s bits).longSurvival x)⁻¹))) ≤
      (∏ _ ∈ takeSet, C0 * sc.increment t / sc.side) *
        (∏ u ∈ takeSet, (s.longSurvival u)⁻¹) *
        (∏ x ∈ openSet, (s.longSurvival x)⁻¹) *
        Real.exp (roundOverlapCost sc t s takeSet openSet) := by
  classical
  have hRHS_nonneg : 0 ≤ (∏ u ∈ takeSet, C0 * sc.increment t / sc.side) *
      (∏ u ∈ takeSet, (s.longSurvival u)⁻¹) *
      (∏ x ∈ openSet, (s.longSurvival x)⁻¹) *
      Real.exp (roundOverlapCost sc t s takeSet openSet) := by
    refine mul_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) (Real.exp_nonneg _)
    · exact Finset.prod_nonneg fun _ _ => div_nonneg (mul_nonneg hC0.le hinc) (Nat.cast_nonneg _)
    · exact Finset.prod_nonneg fun u _ => inv_nonneg.mpr (hlong u).le
    · exact Finset.prod_nonneg fun x _ => inv_nonneg.mpr (hlong x).le
  by_cases hcand : takeSet ⊆ candidates sc t s
  swap
  · have hzero : ∀ bits : sc.grid → Bool,
        ¬ (takeSet ⊆ drawn sc t s (liftBits sc.grid bits) ∧
          ∀ x ∈ openSet, OpenFlipWitness.IsOpen ((transition sc t s bits).raw : Set Point) x) := by
      intro bits ⟨hsub, _⟩
      exact hcand (hsub.trans (Finset.filter_subset _ _))
    have hsumZero : (∑ bits : sc.grid → Bool,
        roundLaw sc t s bits *
          ((if takeSet ⊆ drawn sc t s (liftBits sc.grid bits) ∧
              ∀ x ∈ openSet, OpenFlipWitness.IsOpen ((transition sc t s bits).raw : Set Point) x
            then (1 : ℝ) else 0) *
            (∏ x ∈ openSet, ((transition sc t s bits).longSurvival x)⁻¹))) = 0 := by
      refine Finset.sum_eq_zero fun bits _ => ?_
      rw [ite_eq_right (hzero bits), zero_mul, mul_zero]
    rw [hsumZero]
    exact hRHS_nonneg
  let p : sc.grid → ℝ := fun w => sampling sc t s w.val
  let take : Finset sc.grid := liftGrid sc.grid takeSet
  let sets : List (Finset sc.grid) := roundBlockerSets sc t s openSet
  let avoid : Finset sc.grid := unions sets \ take
  have htake_grid : takeSet ⊆ sc.grid := by
    intro u hu
    exact ((mem_candidates_iff sc t s u).mp (hcand hu)).1
  have hp0 : ∀ w : sc.grid, 0 ≤ p w := fun w =>
    sampling_nonneg sc t s w.val hinc (hshort w.val).le (hlong w.val).le
  have himply : ∀ bits : sc.grid → Bool,
      (takeSet ⊆ drawn sc t s (liftBits sc.grid bits) ∧
        ∀ x ∈ openSet, OpenFlipWitness.IsOpen ((transition sc t s bits).raw : Set Point) x) →
      (∀ w ∈ take, bits w = true) ∧ (∀ w ∈ avoid, bits w = false) := by
    rintro bits ⟨hdraw, hopen⟩
    refine ⟨?_, ?_⟩
    · intro w hw
      have hwIn : w.val ∈ drawn sc t s (liftBits sc.grid bits) :=
        hdraw ((mem_liftGrid sc.grid takeSet w).mp hw)
      have hbit := (Finset.mem_filter.mp hwIn).2
      simpa [liftBits_at sc.grid bits w] using hbit
    · intro w hw
      obtain ⟨hunion, _⟩ := Finset.mem_sdiff.mp hw
      obtain ⟨B, hB, hwB⟩ := (mem_unions_iff sets w).mp hunion
      simp only [sets, roundBlockerSets, List.mem_map, Finset.mem_toList] at hB
      obtain ⟨x, hx, rfl⟩ := hB
      have hdisj := open_after_avoids_blockers sc t s (liftBits sc.grid bits) (hopen x hx)
      have hblk : w.val ∈ longBlockers sc t s x := (mem_liftGrid sc.grid _ w).mp hwB
      have hnot : w.val ∉ drawn sc t s (liftBits sc.grid bits) :=
        Finset.disjoint_right.mp hdisj hblk
      have hcandw : w.val ∈ candidates sc t s := (Finset.mem_filter.mp hblk).1
      cases hb : bits w
      · rfl
      · exfalso
        apply hnot
        exact Finset.mem_filter.mpr ⟨hcandw, by simpa [liftBits_at sc.grid bits w] using hb⟩
  have hnext (bits : sc.grid → Bool) :
      (∏ x ∈ openSet, ((transition sc t s bits).longSurvival x)⁻¹) =
        (∏ x ∈ openSet, (s.longSurvival x)⁻¹) *
          ((sets.map (survivalProduct p)).prod)⁻¹ := by
    have hprod_eq : (sets.map (survivalProduct p)).prod =
        ∏ x ∈ openSet, survivalProduct p (liftGrid sc.grid (longBlockers sc t s x)) := by
      simp only [sets, roundBlockerSets, List.map_map]
      exact list_map_toList_prod openSet _
    have hlong_eq : (∏ x ∈ openSet, ((transition sc t s bits).longSurvival x)⁻¹) =
        ∏ x ∈ openSet, ((s.longSurvival x)⁻¹ *
          (survivalProduct p (liftGrid sc.grid (longBlockers sc t s x)))⁻¹) := by
      refine Finset.prod_congr rfl fun x _ => ?_
      rw [transition_longSurvival_eq_mul_survivalProduct, mul_inv_rev,
        mul_comm ((survivalProduct p _)⁻¹)]
    rw [hlong_eq, Finset.prod_mul_distrib, hprod_eq]
    simp only [Finset.prod_inv_distrib]
  let factor : ℝ := (∏ x ∈ openSet, (s.longSurvival x)⁻¹) * ((sets.map (survivalProduct p)).prod)⁻¹
  have hfactor_nonneg : 0 ≤ factor := by
    refine mul_nonneg (Finset.prod_nonneg fun x _ => inv_nonneg.mpr (hlong x).le) ?_
    exact inv_nonneg.mpr (List.prod_nonneg fun r hr => by
      simp only [List.mem_map] at hr
      obtain ⟨B, _, rfl⟩ := hr
      exact (survivalProduct_pos p B hcap).le)
  have hsets_pos : 0 < (sets.map (survivalProduct p)).prod := by
    apply List.prod_pos
    intro r hr
    simp only [List.mem_map] at hr
    obtain ⟨B, _, rfl⟩ := hr
    exact survivalProduct_pos p B hcap
  have hsum_le :
      (∑ bits : sc.grid → Bool,
        roundLaw sc t s bits *
          ((if takeSet ⊆ drawn sc t s (liftBits sc.grid bits) ∧
              ∀ x ∈ openSet, OpenFlipWitness.IsOpen ((transition sc t s bits).raw : Set Point) x
            then (1 : ℝ) else 0) *
            (∏ x ∈ openSet, ((transition sc t s bits).longSurvival x)⁻¹))) ≤
      ((∏ w ∈ take, p w) * survivalProduct p avoid) * factor := by
    calc
      _ = (∑ bits : sc.grid → Bool,
            if takeSet ⊆ drawn sc t s (liftBits sc.grid bits) ∧
                ∀ x ∈ openSet, OpenFlipWitness.IsOpen ((transition sc t s bits).raw : Set Point) x
            then roundLaw sc t s bits else 0) * factor := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun bits _ => ?_
        rw [hnext bits]
        change roundLaw sc t s bits * ((if _ then (1 : ℝ) else 0) * factor) = _
        split_ifs <;> ring
      _ ≤ (∑ bits : sc.grid → Bool,
            if (∀ w ∈ take, bits w = true) ∧ (∀ w ∈ avoid, bits w = false)
            then roundLaw sc t s bits else 0) * factor := by
        refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun bits _ => ?_) hfactor_nonneg
        have hlaw : 0 ≤ roundLaw sc t s bits :=
          roundLaw_nonneg sc t s bits hinc (fun v => (hshort v).le) (fun v => (hlong v).le)
        split_ifs with h₁ h₂ h₂
        · exact le_rfl
        · exact absurd (himply bits h₁) h₂
        · exact hlaw
        · exact le_rfl
      _ = ((∏ w ∈ take, p w) * survivalProduct p avoid) * factor := by
        congr 1
        simpa [roundLaw, p, survivalProduct] using
          include_avoid_cylinder p take avoid disjoint_sdiff_self_right
  have hsurv : survivalProduct p avoid ≤
      (sets.map (survivalProduct p)).prod * Real.exp (roundOverlapCost sc t s takeSet openSet) :=
    survival_unions_upper p take sets hp0 hcap
  have htake_prod :
      (∏ w ∈ take, p w) ≤
        (∏ _ ∈ takeSet, C0 * sc.increment t / sc.side) * (∏ u ∈ takeSet, (s.longSurvival u)⁻¹) := by
    have hprod_u : (∏ w ∈ take, p w) = ∏ u ∈ takeSet, sampling sc t s u :=
      prod_liftGrid sc.grid takeSet htake_grid (sampling sc t s)
    rw [hprod_u, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun u hu => sampling_nonneg sc t s u hinc (hshort u).le (hlong u).le)
      fun u hu => ?_
    have hn : (0 : ℝ) < sc.side := by exact_mod_cast hside
    have hs : 0 < sc.shortSurvival t u := hshort u
    have hl : 0 < s.longSurvival u := hlong u
    have hu_cand : u ∈ candidates sc t s := hcand hu
    have hcancel := cancel_old_long_weight_upper (δ := sc.increment t) (n := sc.side)
      (short := sc.shortSurvival t u) (long := s.longSurvival u) hn hs hl
    have hstep1 : sampling sc t s u ≤
        (sc.increment t / ((sc.side : ℝ) * sc.shortSurvival t u)) * (s.longSurvival u)⁻¹ := by
      rw [sampling, ite_eq_left hu_cand, compensator]
      exact (le_mul_inv_iff₀ hl).mpr hcancel
    have hinv : (sc.shortSurvival t u)⁻¹ ≤ C0 :=
      inv_le_of_inv_le₀ hC0 (hshortCap u hu)
    have hstep2 : sc.increment t / ((sc.side : ℝ) * sc.shortSurvival t u) ≤
        C0 * sc.increment t / sc.side := by
      rw [div_eq_mul_inv, mul_inv_rev, mul_comm (sc.shortSurvival t u)⁻¹ (sc.side : ℝ)⁻¹]
      have : sc.increment t * ((sc.shortSurvival t u)⁻¹ * (sc.side : ℝ)⁻¹) ≤
          sc.increment t * (C0 * (sc.side : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hinv (inv_nonneg.mpr hn.le)) hinc
      linarith [show sc.increment t * (C0 * (sc.side : ℝ)⁻¹) = C0 * sc.increment t / sc.side by ring]
    exact hstep1.trans (mul_le_mul_of_nonneg_right hstep2 (inv_nonneg.mpr hl.le))
  have htake_nonneg : 0 ≤ ∏ w ∈ take, p w :=
    Finset.prod_nonneg fun w _ => hp0 w
  have hsets_cancel :
      (sets.map (survivalProduct p)).prod * factor = ∏ x ∈ openSet, (s.longSurvival x)⁻¹ := by
    dsimp [factor]
    rw [mul_left_comm, mul_inv_cancel₀ hsets_pos.ne', mul_one]
  calc
    _ ≤ ((∏ w ∈ take, p w) * survivalProduct p avoid) * factor := hsum_le
    _ ≤ ((∏ w ∈ take, p w) *
          ((sets.map (survivalProduct p)).prod * Real.exp (roundOverlapCost sc t s takeSet openSet))) *
          factor :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsurv htake_nonneg) hfactor_nonneg
    _ = (∏ w ∈ take, p w) * ((sets.map (survivalProduct p)).prod * factor) *
          Real.exp (roundOverlapCost sc t s takeSet openSet) := by ring
    _ = (∏ w ∈ take, p w) * (∏ x ∈ openSet, (s.longSurvival x)⁻¹) *
          Real.exp (roundOverlapCost sc t s takeSet openSet) := by rw [hsets_cancel]
    _ ≤ ((∏ u ∈ takeSet, C0 * sc.increment t / sc.side) * (∏ u ∈ takeSet, (s.longSurvival u)⁻¹)) *
          (∏ x ∈ openSet, (s.longSurvival x)⁻¹) *
          Real.exp (roundOverlapCost sc t s takeSet openSet) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right htake_prod
          (Finset.prod_nonneg fun x _ => inv_nonneg.mpr (hlong x).le))
        (Real.exp_nonneg _)

theorem expectationFrom_zero_of_not_active (sc : Schedule) (active : ℕ → State → Prop)
    (hactive_mono : ∀ r s bits, active (r + 1) (transition sc r s bits) → active r s)
    (P : State → ℝ) (q : ℕ) (hP : ∀ out, ¬ active q out → P out = 0) :
    ∀ k r : ℕ, r + k = q → ∀ s : State, ¬ active r s →
      expectationFrom sc P k r s = 0 := by
  intro k
  induction k with
  | zero =>
    intro r hr s hact
    obtain rfl : r = q := by omega
    exact hP s hact
  | succ k ih =>
    intro r hr s hact
    unfold expectationFrom
    refine Finset.sum_eq_zero fun bits _ => ?_
    have hnot : ¬ active (r + 1) (transition sc r s bits) :=
      fun h => hact (hactive_mono r s bits h)
    rw [ih (r + 1) (by omega) (transition sc r s bits) hnot, mul_zero]

def takeAt (T : Finset Point) (roundOf : Point → ℕ) (r : ℕ) : Finset Point :=
  T.filter fun u => roundOf u = r

def takeBefore (T : Finset Point) (roundOf : Point → ℕ) (r : ℕ) : Finset Point :=
  T.filter fun u => roundOf u < r

def takeAfter (T : Finset Point) (roundOf : Point → ℕ) (r : ℕ) : Finset Point :=
  T.filter fun u => r ≤ roundOf u

def openAt (T U : Finset Point) (roundOf : Point → ℕ) (r : ℕ) : Finset Point :=
  takeAfter T roundOf r ∪ U

def roundEvent (T U : Finset Point) (roundOf : Point → ℕ) (r : ℕ) (s : State) : Prop :=
  (∀ u ∈ takeBefore T roundOf r, u ∈ s.raw ∧ s.arrival u = roundOf u + 1) ∧
    (∀ x ∈ openAt T U roundOf r, OpenFlipWitness.IsOpen (s.raw : Set Point) x)

theorem disjoint_takeAt_takeAfter (T : Finset Point) (roundOf : Point → ℕ) (r : ℕ) :
    Disjoint (takeAt T roundOf r) (takeAfter T roundOf (r + 1)) := by
  rw [Finset.disjoint_left]
  intro u hu1 hu2
  simp only [takeAt, takeAfter, Finset.mem_filter] at hu1 hu2
  omega

theorem takeAfter_eq_union (T : Finset Point) (roundOf : Point → ℕ) (r : ℕ) :
    takeAfter T roundOf r = takeAt T roundOf r ∪ takeAfter T roundOf (r + 1) := by
  ext u
  by_cases hu : u ∈ T
  · simp only [takeAfter, takeAt, Finset.mem_union, Finset.mem_filter, hu, true_and]
    omega
  · simp [takeAfter, takeAt, hu]

theorem disjoint_takeAt_openAt (T U : Finset Point) (roundOf : Point → ℕ) (r : ℕ)
    (hdisj : Disjoint T U) :
    Disjoint (takeAt T roundOf r) (openAt T U roundOf (r + 1)) := by
  rw [openAt, Finset.disjoint_union_right]
  refine ⟨disjoint_takeAt_takeAfter T roundOf r, ?_⟩
  exact Finset.disjoint_of_subset_left (Finset.filter_subset _ _) hdisj

theorem openAt_eq_union (T U : Finset Point) (roundOf : Point → ℕ) (r : ℕ) :
    openAt T U roundOf r = takeAt T roundOf r ∪ openAt T U roundOf (r + 1) := by
  rw [openAt, takeAfter_eq_union, Finset.union_assoc, openAt]

theorem roundEvent_step_back (sc : Schedule) (T U : Finset Point) (roundOf : Point → ℕ)
    (r : ℕ) (s : State) (bits : sc.grid → Bool)
    (harr_s : ∀ u ∈ s.raw, s.arrival u ≤ r)
    (hnext : roundEvent T U roundOf (r + 1) (transition sc r s bits)) :
    roundEvent T U roundOf r s ∧
      takeAt T roundOf r ⊆ drawn sc r s (liftBits sc.grid bits) ∧
      ∀ x ∈ openAt T U roundOf (r + 1),
        OpenFlipWitness.IsOpen ((transition sc r s bits).raw : Set Point) x := by
  have hsub_raw : (s.raw : Set Point) ⊆ ((transition sc r s bits).raw : Set Point) := by
    intro x hx
    exact Finset.mem_union_left _ hx
  have htake_draw : takeAt T roundOf r ⊆ drawn sc r s (liftBits sc.grid bits) := by
    intro u hu
    have huT : u ∈ T := (Finset.mem_filter.mp hu).1
    have huR : roundOf u = r := (Finset.mem_filter.mp hu).2
    have huBefore : u ∈ takeBefore T roundOf (r + 1) := by
      rw [takeBefore, Finset.mem_filter]
      exact ⟨huT, by omega⟩
    obtain ⟨hu_raw_next, hu_arr_next⟩ := hnext.1 u huBefore
    change u ∈ s.raw ∪ drawn sc r s (liftBits sc.grid bits) at hu_raw_next
    rcases Finset.mem_union.mp hu_raw_next with hraw | hdraw
    · exfalso
      have h1 : (transition sc r s bits).arrival u = s.arrival u :=
        advance_arrival_of_raw sc r s (liftBits sc.grid bits) hraw
      have h2 := harr_s u hraw
      omega
    · exact hdraw
  refine ⟨⟨?_, ?_⟩, htake_draw, hnext.2⟩
  · intro u hu
    have huT : u ∈ T := (Finset.mem_filter.mp hu).1
    have huR : roundOf u < r := (Finset.mem_filter.mp hu).2
    have huBefore : u ∈ takeBefore T roundOf (r + 1) := by
      rw [takeBefore, Finset.mem_filter]
      exact ⟨huT, by omega⟩
    obtain ⟨hu_raw_next, hu_arr_next⟩ := hnext.1 u huBefore
    change u ∈ s.raw ∪ drawn sc r s (liftBits sc.grid bits) at hu_raw_next
    rcases Finset.mem_union.mp hu_raw_next with hraw | hdraw
    · refine ⟨hraw, ?_⟩
      rw [← advance_arrival_of_raw sc r s (liftBits sc.grid bits) hraw]
      exact hu_arr_next
    · exfalso
      have h1 := advance_arrival_of_drawn sc r s (liftBits sc.grid bits) hdraw
      change (transition sc r s bits).arrival u = r + 1 at h1
      omega
  · intro x hx
    rw [openAt_eq_union, Finset.mem_union] at hx
    rcases hx with htake | hopen
    · have hdraw : x ∈ drawn sc r s (liftBits sc.grid bits) := htake_draw htake
      have hcand : x ∈ candidates sc r s := Finset.filter_subset _ _ hdraw
      exact ((mem_candidates_iff sc r s x).mp hcand).2.2
    · exact OpenFlipWitness.isOpen_of_subset hsub_raw (hnext.2 x hopen)

theorem reachable_step (sc : Schedule) :
    ∀ r t : ℕ, ∀ s₀ s : State, Reachable sc r t s₀ s →
      ∀ bits : sc.grid → Bool, 0 < roundLaw sc (t + r) s bits →
        Reachable sc (r + 1) t s₀ (transition sc (t + r) s bits) := by
  intro r
  induction r with
  | zero =>
    intro t s₀ s hreach bits hpos
    change s = s₀ at hreach
    subst hreach
    exact ⟨bits, hpos, rfl⟩
  | succ r ih =>
    intro t s₀ s hreach bits hpos
    rcases hreach with ⟨b₀, hb₀, htail⟩
    have hstep := ih (t + 1) (transition sc t s₀ b₀) s htail bits
      (by simpa [Nat.add_assoc, Nat.add_comm 1 r] using hpos)
    refine ⟨b₀, hb₀, ?_⟩
    simpa [Nat.add_assoc, Nat.add_comm 1 r] using hstep

open scoped Classical in
theorem dominance_expectation_aux_gen (sc : Schedule) (q : ℕ) (T U : Finset Point)
    (roundOf : Point → ℕ) (active reach : ℕ → State → Prop) (C0 : ℝ) (E_bound : ℕ → ℝ)
    (hdisj : Disjoint T U) (hrounds : ∀ u ∈ T, roundOf u < q)
    (hC0 : 0 < C0) (hside : 0 < sc.side)
    (hinc : ∀ r < q, 0 ≤ sc.increment r)
    (hshort : ∀ r < q, ∀ v, 0 < sc.shortSurvival r v)
    (hshortCap : ∀ u ∈ T, C0⁻¹ ≤ sc.shortSurvival (roundOf u) u)
    (hactive_mono : ∀ r s bits, active (r + 1) (transition sc r s bits) → active r s)
    (hreach_step : ∀ r < q, ∀ s bits, reach r s → 0 < roundLaw sc r s bits →
      reach (r + 1) (transition sc r s bits))
    (hcap : ∀ r < q, ∀ s, reach r s → active r s → ∀ w : sc.grid, sampling sc r s w.val ≤ 1 / 2)
    (hoverlap : ∀ r < q, ∀ s, reach r s → active r s →
      roundOverlapCost sc r s (takeAt T roundOf r) (openAt T U roundOf (r + 1)) ≤ E_bound r) :
    ∀ k r : ℕ, r + k = q → ∀ s : State, reach r s →
      (∀ v, 0 < s.longSurvival v) → (∀ u ∈ s.raw, s.arrival u ≤ r) →
      expectationFrom sc (fun out =>
          if active q out ∧ roundEvent T U roundOf q out
          then ∏ x ∈ openAt T U roundOf q, (out.longSurvival x)⁻¹ else 0) k r s ≤
        (if active r s ∧ roundEvent T U roundOf r s
         then (∏ u ∈ takeAfter T roundOf r, C0 * sc.increment (roundOf u) / sc.side) *
           Real.exp (∑ j ∈ Finset.Ico r q, E_bound j) *
           ∏ x ∈ openAt T U roundOf r, (s.longSurvival x)⁻¹
         else 0) := by
  let term : State → ℝ := fun out =>
    if active q out ∧ roundEvent T U roundOf q out
    then ∏ x ∈ openAt T U roundOf q, (out.longSurvival x)⁻¹ else 0
  have hterm_zero : ∀ out, ¬ active q out → term out = 0 := by
    intro out hout
    simp [term, hout]
  intro k
  induction k with
  | zero =>
    intro r hr s _ _ _
    have hrq : r = q := by omega
    rw [hrq]
    have htakeEmpty : takeAfter T roundOf q = ∅ := by
      ext u
      simp only [takeAfter, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hu
      exact Nat.not_le_of_gt (hrounds u hu)
    simp only [expectationFrom]
    rw [htakeEmpty, Finset.prod_empty, Finset.Ico_self, Finset.sum_empty, Real.exp_zero,
      mul_one, one_mul]
  | succ k ih =>
    intro r hr s hreach_s hlong_s harr_s
    have hrq : r < q := by omega
    have hr1 : (r + 1) + k = q := by omega
    by_cases hact : active r s
    swap
    · have hexp0 : expectationFrom sc term (k + 1) r s = 0 :=
        expectationFrom_zero_of_not_active sc active hactive_mono term q hterm_zero
          (k + 1) r hr s hact
      have hfalse : ¬ (active r s ∧ roundEvent T U roundOf r s) := fun ⟨h, _⟩ => hact h
      change expectationFrom sc term (k + 1) r s ≤ _
      rw [hexp0, ite_eq_right hfalse]
    have hcap_r : ∀ w : sc.grid, sampling sc r s w.val ≤ 1 / 2 := hcap r hrq s hreach_s hact
    have hlong_next : ∀ bits : sc.grid → Bool, ∀ v, 0 < (transition sc r s bits).longSurvival v := by
      intro bits v
      change 0 < nextLongSurvival sc r s v
      unfold nextLongSurvival
      refine mul_pos (hlong_s v) (Finset.prod_pos fun w hw => ?_)
      have hw_grid : w ∈ sc.grid := longBlockers_subset_grid sc r s v hw
      linarith [hcap_r ⟨w, hw_grid⟩]
    have harr_next : ∀ bits : sc.grid → Bool, ∀ u ∈ (transition sc r s bits).raw,
        (transition sc r s bits).arrival u ≤ r + 1 := by
      intro bits u hu
      dsimp only [transition] at hu ⊢
      rcases Finset.mem_union.mp hu with hraw | hdraw
      · rw [advance_arrival_of_raw sc r s (liftBits sc.grid bits) hraw]
        exact (harr_s u hraw).trans (Nat.le_succ r)
      · rw [advance_arrival_of_drawn sc r s (liftBits sc.grid bits) hdraw]
    let remScale : ℝ :=
      (∏ u ∈ takeAfter T roundOf (r + 1), C0 * sc.increment (roundOf u) / sc.side) *
        Real.exp (∑ j ∈ Finset.Ico (r + 1) q, E_bound j)
    have hremScale_nonneg : 0 ≤ remScale := by
      refine mul_nonneg (Finset.prod_nonneg fun u hu => ?_) (Real.exp_nonneg _)
      rw [takeAfter, Finset.mem_filter] at hu
      exact div_nonneg (mul_nonneg hC0.le (hinc (roundOf u) (hrounds u hu.1))) (Nat.cast_nonneg _)
    have hlaw_nonneg : ∀ bits : sc.grid → Bool, 0 ≤ roundLaw sc r s bits := fun bits =>
      roundLaw_nonneg sc r s bits (hinc r hrq) (fun v => (hshort r hrq v).le)
        (fun v => (hlong_s v).le)
    have hstep_ih :
        expectationFrom sc term (k + 1) r s ≤
          remScale * ∑ bits : sc.grid → Bool,
            roundLaw sc r s bits *
              (if active (r + 1) (transition sc r s bits) ∧
                  roundEvent T U roundOf (r + 1) (transition sc r s bits)
               then ∏ x ∈ openAt T U roundOf (r + 1), ((transition sc r s bits).longSurvival x)⁻¹
               else 0) := by
      change (∑ bits : sc.grid → Bool,
          roundLaw sc r s bits * expectationFrom sc term k (r + 1) (transition sc r s bits)) ≤ _
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun bits _ => ?_
      by_cases hpos : 0 < roundLaw sc r s bits
      · have hreach_next : reach (r + 1) (transition sc r s bits) :=
          hreach_step r hrq s bits hreach_s hpos
        have hih := ih (r + 1) hr1 (transition sc r s bits) hreach_next
          (hlong_next bits) (harr_next bits)
        have hmul := mul_le_mul_of_nonneg_left hih hpos.le
        refine hmul.trans_eq ?_
        split_ifs <;> simp only [remScale] <;> ring
      · have hzero : roundLaw sc r s bits = 0 := le_antisymm (not_lt.mp hpos) (hlaw_nonneg bits)
        rw [hzero, zero_mul, zero_mul, mul_zero]
    by_cases hre : roundEvent T U roundOf r s
    swap
    · have hzero : ∀ bits : sc.grid → Bool,
          ¬ (active (r + 1) (transition sc r s bits) ∧
            roundEvent T U roundOf (r + 1) (transition sc r s bits)) := by
        intro bits ⟨_, hnext⟩
        exact hre (roundEvent_step_back sc T U roundOf r s bits harr_s hnext).1
      have hsum0 : (∑ bits : sc.grid → Bool,
          roundLaw sc r s bits *
            (if active (r + 1) (transition sc r s bits) ∧
                roundEvent T U roundOf (r + 1) (transition sc r s bits)
             then ∏ x ∈ openAt T U roundOf (r + 1), ((transition sc r s bits).longSurvival x)⁻¹
             else 0)) = 0 := by
        refine Finset.sum_eq_zero fun bits _ => ?_
        rw [ite_eq_right (hzero bits), mul_zero]
      have hfalse : ¬ (active r s ∧ roundEvent T U roundOf r s) := fun ⟨_, h⟩ => hre h
      rw [ite_eq_right hfalse]
      calc
        expectationFrom sc term (k + 1) r s ≤
            remScale * ∑ bits : sc.grid → Bool,
              roundLaw sc r s bits *
                (if active (r + 1) (transition sc r s bits) ∧
                    roundEvent T U roundOf (r + 1) (transition sc r s bits)
                 then ∏ x ∈ openAt T U roundOf (r + 1), ((transition sc r s bits).longSurvival x)⁻¹
                 else 0) := hstep_ih
        _ = remScale * 0 := by rw [hsum0]
        _ = 0 := mul_zero _
    have hsingle :
        (∑ bits : sc.grid → Bool,
          roundLaw sc r s bits *
            (if active (r + 1) (transition sc r s bits) ∧
                roundEvent T U roundOf (r + 1) (transition sc r s bits)
             then ∏ x ∈ openAt T U roundOf (r + 1), ((transition sc r s bits).longSurvival x)⁻¹
             else 0)) ≤
          (∏ u ∈ takeAt T roundOf r, C0 * sc.increment r / sc.side) *
            (∏ u ∈ takeAt T roundOf r, (s.longSurvival u)⁻¹) *
            (∏ x ∈ openAt T U roundOf (r + 1), (s.longSurvival x)⁻¹) *
            Real.exp (roundOverlapCost sc r s (takeAt T roundOf r) (openAt T U roundOf (r + 1))) := by
      refine le_trans ?_ (step_upper sc r s (takeAt T roundOf r) (openAt T U roundOf (r + 1)) C0
        hC0 hside (hinc r hrq) (hshort r hrq) ?_ hlong_s hcap_r)
      · refine Finset.sum_le_sum fun bits _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (hlaw_nonneg bits)
        by_cases hcond : active (r + 1) (transition sc r s bits) ∧
            roundEvent T U roundOf (r + 1) (transition sc r s bits)
        · have hback := roundEvent_step_back sc T U roundOf r s bits harr_s hcond.2
          have hcond2 : takeAt T roundOf r ⊆ drawn sc r s (liftBits sc.grid bits) ∧
              ∀ x ∈ openAt T U roundOf (r + 1),
                OpenFlipWitness.IsOpen ((transition sc r s bits).raw : Set Point) x :=
            ⟨hback.2.1, hback.2.2⟩
          rw [ite_eq_left hcond, ite_eq_left hcond2, one_mul]
        · rw [ite_eq_right hcond]
          split_ifs
          · rw [one_mul]
            exact Finset.prod_nonneg fun x _ => inv_nonneg.mpr (hlong_next bits x).le
          · rw [zero_mul]
      · intro u hu
        rw [takeAt, Finset.mem_filter] at hu
        simpa [hu.2] using hshortCap u hu.1
    have hRHS_eq :
        remScale *
            ((∏ u ∈ takeAt T roundOf r, C0 * sc.increment r / sc.side) *
              (∏ u ∈ takeAt T roundOf r, (s.longSurvival u)⁻¹) *
              (∏ x ∈ openAt T U roundOf (r + 1), (s.longSurvival x)⁻¹) *
              Real.exp (roundOverlapCost sc r s (takeAt T roundOf r) (openAt T U roundOf (r + 1)))) ≤
          (∏ u ∈ takeAfter T roundOf r, C0 * sc.increment (roundOf u) / sc.side) *
            Real.exp (∑ j ∈ Finset.Ico r q, E_bound j) *
            ∏ x ∈ openAt T U roundOf r, (s.longSurvival x)⁻¹ := by
      have htake_prod :
          (∏ u ∈ takeAt T roundOf r, C0 * sc.increment r / sc.side) *
            (∏ u ∈ takeAfter T roundOf (r + 1), C0 * sc.increment (roundOf u) / sc.side) =
          ∏ u ∈ takeAfter T roundOf r, C0 * sc.increment (roundOf u) / sc.side := by
        have hcongr : (∏ u ∈ takeAt T roundOf r, C0 * sc.increment r / sc.side) =
            ∏ u ∈ takeAt T roundOf r, C0 * sc.increment (roundOf u) / sc.side := by
          refine Finset.prod_congr rfl fun u hu => ?_
          rw [(Finset.mem_filter.mp hu).2]
        rw [hcongr, takeAfter_eq_union T roundOf r, Finset.prod_union (disjoint_takeAt_takeAfter T roundOf r)]
      have hopen_prod :
          (∏ u ∈ takeAt T roundOf r, (s.longSurvival u)⁻¹) *
            (∏ x ∈ openAt T U roundOf (r + 1), (s.longSurvival x)⁻¹) =
          ∏ x ∈ openAt T U roundOf r, (s.longSurvival x)⁻¹ := by
        rw [openAt_eq_union T U roundOf r, Finset.prod_union (disjoint_takeAt_openAt T U roundOf r hdisj)]
      have hexp_le :
          Real.exp (roundOverlapCost sc r s (takeAt T roundOf r) (openAt T U roundOf (r + 1))) *
            Real.exp (∑ j ∈ Finset.Ico (r + 1) q, E_bound j) ≤
          Real.exp (∑ j ∈ Finset.Ico r q, E_bound j) := by
        rw [← Real.exp_add, Finset.sum_eq_sum_Ico_succ_bot hrq]
        exact Real.exp_le_exp.mpr (add_le_add (hoverlap r hrq s hreach_s hact) le_rfl)
      have hopen_nonneg : 0 ≤ ∏ x ∈ openAt T U roundOf r, (s.longSurvival x)⁻¹ :=
        Finset.prod_nonneg fun x _ => inv_nonneg.mpr (hlong_s x).le
      have htake_nonneg :
          0 ≤ ∏ u ∈ takeAfter T roundOf r, C0 * sc.increment (roundOf u) / sc.side := by
        refine Finset.prod_nonneg fun u hu => ?_
        rw [takeAfter, Finset.mem_filter] at hu
        exact div_nonneg (mul_nonneg hC0.le (hinc (roundOf u) (hrounds u hu.1))) (Nat.cast_nonneg _)
      calc
        _ = ((∏ u ∈ takeAt T roundOf r, C0 * sc.increment r / sc.side) *
              (∏ u ∈ takeAfter T roundOf (r + 1), C0 * sc.increment (roundOf u) / sc.side)) *
              (Real.exp (roundOverlapCost sc r s (takeAt T roundOf r) (openAt T U roundOf (r + 1))) *
                Real.exp (∑ j ∈ Finset.Ico (r + 1) q, E_bound j)) *
              ((∏ u ∈ takeAt T roundOf r, (s.longSurvival u)⁻¹) *
                (∏ x ∈ openAt T U roundOf (r + 1), (s.longSurvival x)⁻¹)) := by
          dsimp [remScale]
          ring
        _ = (∏ u ∈ takeAfter T roundOf r, C0 * sc.increment (roundOf u) / sc.side) *
              (Real.exp (roundOverlapCost sc r s (takeAt T roundOf r) (openAt T U roundOf (r + 1))) *
                Real.exp (∑ j ∈ Finset.Ico (r + 1) q, E_bound j)) *
              ∏ x ∈ openAt T U roundOf r, (s.longSurvival x)⁻¹ := by
          rw [htake_prod, hopen_prod]
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hexp_le htake_nonneg) hopen_nonneg
    rw [ite_eq_left ⟨hact, hre⟩]
    exact hstep_ih.trans ((mul_le_mul_of_nonneg_left hsingle hremScale_nonneg).trans hRHS_eq)

open scoped Classical in
theorem dominance_expectation_aux (sc : Schedule) (q : ℕ) (T U : Finset Point)
    (roundOf : Point → ℕ) (active : ℕ → State → Prop) (C0 : ℝ) (E_bound : ℕ → ℝ)
    (hdisj : Disjoint T U) (hrounds : ∀ u ∈ T, roundOf u < q)
    (hC0 : 0 < C0) (hside : 0 < sc.side)
    (hinc : ∀ r < q, 0 ≤ sc.increment r)
    (hshort : ∀ r < q, ∀ v, 0 < sc.shortSurvival r v)
    (hshortCap : ∀ u ∈ T, C0⁻¹ ≤ sc.shortSurvival (roundOf u) u)
    (hactive_mono : ∀ r s bits, active (r + 1) (transition sc r s bits) → active r s)
    (hcap : ∀ r < q, ∀ s, active r s → ∀ w : sc.grid, sampling sc r s w.val ≤ 1 / 2)
    (hoverlap : ∀ r < q, ∀ s, active r s →
      roundOverlapCost sc r s (takeAt T roundOf r) (openAt T U roundOf (r + 1)) ≤ E_bound r) :
    ∀ k r : ℕ, r + k = q → ∀ s : State,
      (∀ v, 0 < s.longSurvival v) → (∀ u ∈ s.raw, s.arrival u ≤ r) →
      expectationFrom sc (fun out =>
          if active q out ∧ roundEvent T U roundOf q out
          then ∏ x ∈ openAt T U roundOf q, (out.longSurvival x)⁻¹ else 0) k r s ≤
        (if active r s ∧ roundEvent T U roundOf r s
         then (∏ u ∈ takeAfter T roundOf r, C0 * sc.increment (roundOf u) / sc.side) *
           Real.exp (∑ j ∈ Finset.Ico r q, E_bound j) *
           ∏ x ∈ openAt T U roundOf r, (s.longSurvival x)⁻¹
         else 0) :=
  fun k r hr s hlong harr =>
    dominance_expectation_aux_gen sc q T U roundOf active (fun _ _ => True) C0 E_bound
      hdisj hrounds hC0 hside hinc hshort hshortCap hactive_mono (fun _ _ _ _ _ _ => trivial)
      (fun r hr s _ hact => hcap r hr s hact)
      (fun r hr s _ hact => hoverlap r hr s hact)
      k r hr s trivial hlong harr

open scoped Classical in
/-- Multi-round sub-Poisson upper-dominance (Lemma 4.1) restricted to states
`Reachable` from `(0, initial)` at each intermediate round. -/
theorem dominance_expectation_le_reachable (sc : Schedule) (q : ℕ) (T U : Finset Point)
    (roundOf : Point → ℕ) (active : ℕ → State → Prop) (C0 : ℝ) (E_bound : ℕ → ℝ)
    (hdisj : Disjoint T U) (hrounds : ∀ u ∈ T, roundOf u < q)
    (hC0 : 0 < C0) (hside : 0 < sc.side)
    (hinc : ∀ r < q, 0 ≤ sc.increment r)
    (hshort : ∀ r < q, ∀ v, 0 < sc.shortSurvival r v)
    (hshortCap : ∀ u ∈ T, C0⁻¹ ≤ sc.shortSurvival (roundOf u) u)
    (hactive_mono : ∀ r s bits, active (r + 1) (transition sc r s bits) → active r s)
    (hcap : ∀ r < q, ∀ s, Reachable sc r 0 initial s → active r s →
      ∀ w : sc.grid, sampling sc r s w.val ≤ 1 / 2)
    (hoverlap : ∀ r < q, ∀ s, Reachable sc r 0 initial s → active r s →
      roundOverlapCost sc r s (takeAt T roundOf r) (openAt T U roundOf (r + 1)) ≤ E_bound r) :
    expectationFrom sc (fun out =>
        if active q out ∧
            (∀ u ∈ T, u ∈ out.raw ∧ out.arrival u = roundOf u + 1) ∧
            (∀ x ∈ U, OpenFlipWitness.IsOpen (out.raw : Set Point) x)
        then ∏ x ∈ U, (out.longSurvival x)⁻¹ else 0) q 0 initial ≤
      (∏ u ∈ T, C0 * sc.increment (roundOf u) / sc.side) *
        Real.exp (∑ j ∈ Finset.range q, E_bound j) := by
  have haux := dominance_expectation_aux_gen sc q T U roundOf active
    (fun r s => Reachable sc r 0 initial s) C0 E_bound hdisj hrounds
    hC0 hside hinc hshort hshortCap hactive_mono
    (fun r _ s bits hr hpos => by simpa using reachable_step sc r 0 initial s hr bits (by simpa using hpos))
    hcap hoverlap q 0 (zero_add q) initial (by rfl)
    (fun _ => zero_lt_one) (fun u hu => by simp [initial] at hu)
  have htakeBefore_q : takeBefore T roundOf q = T := by
    ext u
    simp only [takeBefore, Finset.mem_filter, and_iff_left_iff_imp]
    exact hrounds u
  have hopen_q : openAt T U roundOf q = U := by
    ext x
    simp only [openAt, takeAfter, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hx, hle⟩ | hx)
      · exact absurd (hrounds x hx) (Nat.not_lt.mpr hle)
      · exact hx
    · exact Or.inr
  have htakeAfter_0 : takeAfter T roundOf 0 = T := by
    ext u
    simp [takeAfter]
  have hIco_0 : Finset.Ico 0 q = Finset.range q := Nat.Ico_zero_eq_range q
  have hevent_q : ∀ out, roundEvent T U roundOf q out ↔
      (∀ u ∈ T, u ∈ out.raw ∧ out.arrival u = roundOf u + 1) ∧
        (∀ x ∈ U, OpenFlipWitness.IsOpen (out.raw : Set Point) x) := by
    intro out
    simp [roundEvent, htakeBefore_q, hopen_q]
  have hlong_init : (∏ x ∈ openAt T U roundOf 0, (initial.longSurvival x)⁻¹) = 1 := by
    simp [initial]
  have hLHS :
      expectationFrom sc (fun out =>
          if active q out ∧
              (∀ u ∈ T, u ∈ out.raw ∧ out.arrival u = roundOf u + 1) ∧
              (∀ x ∈ U, OpenFlipWitness.IsOpen (out.raw : Set Point) x)
          then ∏ x ∈ U, (out.longSurvival x)⁻¹ else 0) q 0 initial =
        expectationFrom sc (fun out =>
          if active q out ∧ roundEvent T U roundOf q out
          then ∏ x ∈ openAt T U roundOf q, (out.longSurvival x)⁻¹ else 0) q 0 initial := by
    congr 1
    funext out
    simp only [hevent_q, hopen_q]
  rw [hLHS]
  refine haux.trans ?_
  rw [htakeAfter_0, hIco_0, hlong_init, mul_one]
  split_ifs
  · exact le_rfl
  · refine mul_nonneg (Finset.prod_nonneg fun u hu => ?_) (Real.exp_nonneg _)
    exact div_nonneg (mul_nonneg hC0.le (hinc (roundOf u) (hrounds u hu))) (Nat.cast_nonneg _)

open scoped Classical in
/-- Multi-round sub-Poisson upper-dominance (Lemma 4.1) for a fixed arrival schedule `roundOf`. -/
theorem dominance_expectation_le (sc : Schedule) (q : ℕ) (T U : Finset Point)
    (roundOf : Point → ℕ) (active : ℕ → State → Prop) (C0 : ℝ) (E_bound : ℕ → ℝ)
    (hdisj : Disjoint T U) (hrounds : ∀ u ∈ T, roundOf u < q)
    (hC0 : 0 < C0) (hside : 0 < sc.side)
    (hinc : ∀ r < q, 0 ≤ sc.increment r)
    (hshort : ∀ r < q, ∀ v, 0 < sc.shortSurvival r v)
    (hshortCap : ∀ u ∈ T, C0⁻¹ ≤ sc.shortSurvival (roundOf u) u)
    (hactive_mono : ∀ r s bits, active (r + 1) (transition sc r s bits) → active r s)
    (hcap : ∀ r < q, ∀ s, active r s → ∀ w : sc.grid, sampling sc r s w.val ≤ 1 / 2)
    (hoverlap : ∀ r < q, ∀ s, active r s →
      roundOverlapCost sc r s (takeAt T roundOf r) (openAt T U roundOf (r + 1)) ≤ E_bound r) :
    expectationFrom sc (fun out =>
        if active q out ∧
            (∀ u ∈ T, u ∈ out.raw ∧ out.arrival u = roundOf u + 1) ∧
            (∀ x ∈ U, OpenFlipWitness.IsOpen (out.raw : Set Point) x)
        then ∏ x ∈ U, (out.longSurvival x)⁻¹ else 0) q 0 initial ≤
      (∏ u ∈ T, C0 * sc.increment (roundOf u) / sc.side) *
        Real.exp (∑ j ∈ Finset.range q, E_bound j) :=
  dominance_expectation_le_reachable sc q T U roundOf active C0 E_bound hdisj hrounds
    hC0 hside hinc hshort hshortCap hactive_mono
    (fun r hr s _ hact => hcap r hr s hact)
    (fun r hr s _ hact => hoverlap r hr s hact)

end SubPoissonDominance

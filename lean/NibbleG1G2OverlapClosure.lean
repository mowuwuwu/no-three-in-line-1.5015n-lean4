import NibbleG4OverlapDrift
import NibbleConcreteG2Closure
import NibbleClosuresG2Conflict
import NibbleCertifiedLineLoad
import NibbleRound0Codegree
import NibbleMedLineGamma
import NibbleReplayBridge

/-! Uniform `roundOverlapCost` engine and certified pair-shared-blocker caps for the
Lemma 4.1 dominance family (`Comp.yov`, `Comp.g2line`, `Comp.g1a`).

1. `general_roundOverlapCost_le`: for any `takeSet, openSet` of size `≤ k`,
   if every sampling probability is `≤ pmax` and every distinct pair in `openSet`
   shares at most `pairCap` in `2 * sampling` weight on `longBlockers`, then
   `roundOverlapCost sc r s takeSet openSet ≤ 2 * k^2 * pmax + k^2 * pairCap`.
2. `shared_longBlockers_pair_sum_le`: splits `longBlockers a ∩ longBlockers b`
   into off-line witnesses (`rawOverlap`, bounded via `Yov` and `G4_sampling_cap`)
   and collinear blockers (`det a b x = 0`, bounded via `G3` when `a(L) ≤ aStar0 n`
   and via `G2line` when `aStar0 n < a(L)`).
3. `certified_general_hoverlap_sum_le`: establishes the constant cross-round budget
   `C_E k` for all certified rounds `t < certifiedRounds eta0 n`. -/

set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000

open GridLineSupports RawNibbleProcess RawNibbleLaw NibbleClockWeights NibbleDirectionSupports
open CertificateScheduleSetup NibbleConcreteInstantiation NibbleConcreteG1G2G3G4Defs
open NibbleGammaEventOne NibbleGammaSystem NibbleG4OverlapDrift NibbleConcreteG2Closure
open NibbleClosuresG2Conflict NibbleCertifiedLineLoad NibbleRound0Codegree NibbleMedLineGamma
open NibbleReplayBridge SubPoissonDominance SubPoissonMomentClosures
open GridCodegreeGrouping NibbleAsymptoticRates PrimitiveLineDivisors PrimitiveLineHitting
open Filter
open scoped BigOperators Classical Topology

namespace NibbleG1G2OverlapClosure

section Unpackers

private theorem certifiedPlan_cutoff_eq (cutoff : ℕ) (η : ℝ) (n : ℕ) :
    (certifiedPlan cutoff η n).cutoff = cutoff := by
  have h : ∀ (st : List NibblePlanSubdivision.Stage) (c : ℕ) (η' : ℝ) (m : ℕ),
      (NibblePlanBounds.subdividedPlan st c η' m).cutoff = c := fun _ _ _ _ => rfl
  exact h _ cutoff η n

private theorem certifiedPlan_grid_eq (cutoff : ℕ) (η : ℝ) (n : ℕ) :
    (certifiedPlan cutoff η n).grid = RawNibbleTarget.grid n := by
  have h : ∀ (st : List NibblePlanSubdivision.Stage) (c : ℕ) (η' : ℝ) (m : ℕ),
      (NibblePlanBounds.subdividedPlan st c η' m).grid = RawNibbleTarget.grid m := fun _ _ _ _ => rfl
  exact h _ cutoff η n

private theorem certifiedPlan_side_eq (cutoff : ℕ) (η : ℝ) (n : ℕ) :
    (certifiedPlan cutoff η n).side = n := by
  have h : ∀ (st : List NibblePlanSubdivision.Stage) (c : ℕ) (η' : ℝ) (m : ℕ),
      (NibblePlanBounds.subdividedPlan st c η' m).side = m := fun _ _ _ _ => rfl
  exact h _ cutoff η n

private theorem certifiedSchedule_grid_eq (cutoff : ℕ) (η : ℝ) (n : ℕ) :
    (certifiedSchedule cutoff η n).grid = RawNibbleTarget.grid n := by
  have h : ∀ (st : List NibblePlanSubdivision.Stage) (c : ℕ) (η' : ℝ) (m : ℕ),
      (NibblePlanBounds.subdividedSchedule st c η' m).grid = RawNibbleTarget.grid m := fun _ _ _ _ => rfl
  rw [certifiedSchedule, NibbleRectanglePlan.rectangleSchedule]
  exact h _ cutoff η n

private theorem certifiedSchedule_side_eq (cutoff : ℕ) (η : ℝ) (n : ℕ) :
    (certifiedSchedule cutoff η n).side = n := by
  have h : ∀ (st : List NibblePlanSubdivision.Stage) (c : ℕ) (η' : ℝ) (m : ℕ),
      (NibblePlanBounds.subdividedSchedule st c η' m).side = m := fun _ _ _ _ => rfl
  rw [certifiedSchedule, NibbleRectanglePlan.rectangleSchedule]
  exact h _ cutoff η n

private theorem certifiedSchedule_shortSurvival_nonneg (n r : ℕ) (v : Point) :
    0 ≤ (certifiedSchedule cutoff0 eta0 n).shortSurvival r v := by
  rw [certifiedSchedule, NibbleRectanglePlan.rectangleSchedule]
  exact NibblePlanBounds.subdividedSchedule_shortSurvival_nonneg
    (certifiedStages.map (NibbleRectanglePlan.latticeStage n)) cutoff0 eta0 n r v

private theorem schedule_longDirection_iff (plan : Plan) (v w : Point) :
    (schedule plan).longDirection v w ↔ plan.cutoff < stepSize v w :=
  Iff.rfl

private theorem certifiedSchedule_longDirection_iff (n : ℕ) (v w : Point) :
    (certifiedSchedule cutoff0 eta0 n).longDirection v w ↔ cutoff0 < stepSize v w := by
  rw [← schedule_certifiedPlan_eq n, schedule_longDirection_iff, certifiedPlan_cutoff_eq]

end Unpackers

attribute [local irreducible] certifiedSchedule certifiedPlan certifiedStages
attribute [local irreducible] CertificateRectangleSchedule.stages
attribute [local irreducible] CertificateLeafPartition.fullLeaves
attribute [local irreducible] NibblePlanBounds.subdividedStages

section GeneralOverlapCost

private theorem weighted_inter_unions_le {ι : Type*} [DecidableEq ι]
    (weight : ι → ℝ) (f : Finset ι) (sets : List (Finset ι)) (cap : ℝ)
    (hweight : ∀ x, 0 ≤ weight x)
    (hpair : ∀ g ∈ sets, (∑ x ∈ f ∩ g, weight x) ≤ cap) :
    (∑ x ∈ f ∩ NibbleOverlapFactors.unions sets, weight x) ≤ (sets.length : ℝ) * cap := by
  induction sets with
  | nil => simp [NibbleOverlapFactors.unions]
  | cons g tail ih =>
    rw [NibbleOverlapFactors.unions, Finset.inter_union_distrib_left]
    have hsum : (∑ x ∈ (f ∩ NibbleOverlapFactors.unions tail) ∪ (f ∩ g), weight x) ≤
        (∑ x ∈ f ∩ NibbleOverlapFactors.unions tail, weight x) + (∑ x ∈ f ∩ g, weight x) := by
      linarith only [Finset.sum_union_inter (s₁ := f ∩ NibbleOverlapFactors.unions tail)
        (s₂ := f ∩ g) (f := weight),
        Finset.sum_nonneg (s := (f ∩ NibbleOverlapFactors.unions tail) ∩ (f ∩ g)) (fun x _ => hweight x)]
    have htail := ih fun a ha => hpair a (List.mem_cons_of_mem g ha)
    have hhead := hpair g List.mem_cons_self
    exact hsum.trans ((add_le_add htail hhead).trans_eq (by simp [add_mul]))

theorem liftGrid_card_le (grid A : Finset Point) :
    (liftGrid grid A).card ≤ A.card := by
  refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
  · intro x hx
    exact (mem_liftGrid grid A x).mp hx
  · intro _ _ _ _ h
    exact Subtype.ext h

/-- Generalized list-level overlap cost bound with a non-empty `req` (`takeSet`) term. -/
theorem general_overlapCost_le {ι : Type*} [DecidableEq ι]
    (p : ι → ℝ) (req : Finset ι) (sets : List (Finset ι)) (pmax pairCap : ℝ)
    (hpmax : 0 ≤ pmax) (hpair0 : 0 ≤ pairCap)
    (hp : ∀ x, 0 ≤ p x ∧ p x ≤ pmax)
    (hpair : sets.Pairwise (fun f g => (∑ x ∈ f ∩ g, 2 * p x) ≤ pairCap)) :
    NibbleOverlapFactors.overlapCost p req sets ≤
      (sets.length : ℝ) * (req.card : ℝ) * (2 * pmax) + (sets.length : ℝ) ^ 2 * pairCap := by
  induction sets with
  | nil => simp [NibbleOverlapFactors.overlapCost]
  | cons f tail ih =>
    obtain ⟨hf, ht⟩ := List.pairwise_cons.mp hpair
    have hw_nn : ∀ x, 0 ≤ 2 * p x := fun x => mul_nonneg (by norm_num) (hp x).1
    have hsplit : (∑ x ∈ f ∩ (NibbleOverlapFactors.unions tail ∪ req), 2 * p x) ≤
        (∑ x ∈ f ∩ NibbleOverlapFactors.unions tail, 2 * p x) + (∑ x ∈ f ∩ req, 2 * p x) := by
      rw [Finset.inter_union_distrib_left]
      linarith only [Finset.sum_union_inter (s₁ := f ∩ NibbleOverlapFactors.unions tail)
        (s₂ := f ∩ req) (f := fun x => 2 * p x),
        Finset.sum_nonneg (s := (f ∩ NibbleOverlapFactors.unions tail) ∩ (f ∩ req)) (fun x _ => hw_nn x)]
    have htail_inter : (∑ x ∈ f ∩ NibbleOverlapFactors.unions tail, 2 * p x) ≤
        (tail.length : ℝ) * pairCap :=
      weighted_inter_unions_le (fun x => 2 * p x) f tail pairCap hw_nn hf
    have hreq_inter : (∑ x ∈ f ∩ req, 2 * p x) ≤ (req.card : ℝ) * (2 * pmax) := by
      calc
        ∑ x ∈ f ∩ req, 2 * p x ≤ ∑ _x ∈ f ∩ req, 2 * pmax :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hp x).2 (by norm_num)
        _ = ((f ∩ req).card : ℝ) * (2 * pmax) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (req.card : ℝ) * (2 * pmax) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card Finset.inter_subset_right)
            (by positivity)
    have hstep := ih ht
    simp only [NibbleOverlapFactors.overlapCost, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hlen_nn : (0 : ℝ) ≤ tail.length := Nat.cast_nonneg _
    nlinarith [mul_nonneg hlen_nn hpair0]

/-- **General `roundOverlapCost` engine for Lemma 4.1 (`Comp.yov`, `Comp.g2line`, `Comp.g1a`).**
Bounds `roundOverlapCost sc r s takeSet openSet` for arbitrary `takeSet` and `openSet`
of cardinality at most `k` by `2 * k^2 * pmax + k^2 * pairCap`. -/
theorem general_roundOverlapCost_le (sc : Schedule) (r : ℕ) (s : State)
    (takeSet openSet : Finset Point) (k : ℕ) (pmax pairCap : ℝ)
    (htake : takeSet.card ≤ k) (hopen : openSet.card ≤ k)
    (hpmax : 0 ≤ pmax) (hpair0 : 0 ≤ pairCap)
    (hp : ∀ x, 0 ≤ sampling sc r s x ∧ sampling sc r s x ≤ pmax)
    (hpair : ∀ a ∈ openSet, ∀ b ∈ openSet, a ≠ b →
      (∑ x ∈ longBlockers sc r s a ∩ longBlockers sc r s b, 2 * sampling sc r s x) ≤ pairCap) :
    roundOverlapCost sc r s takeSet openSet ≤
      2 * (k : ℝ) ^ 2 * pmax + (k : ℝ) ^ 2 * pairCap := by
  unfold roundOverlapCost
  have hlen : (roundBlockerSets sc r s openSet).length = openSet.card := by
    simp [roundBlockerSets]
  have hlist : (roundBlockerSets sc r s openSet).Pairwise
      (fun f g => (∑ x ∈ f ∩ g, 2 * sampling sc r s x.val) ≤ pairCap) := by
    rw [roundBlockerSets, List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (Finset.nodup_toList openSet)
    intro a b ha hb hab
    have hSubset : longBlockers sc r s a ∩ longBlockers sc r s b ⊆ sc.grid :=
      fun x hx => longBlockers_subset_grid sc r s a (Finset.mem_inter.mp hx).1
    have hinter : liftGrid sc.grid (longBlockers sc r s a) ∩
        liftGrid sc.grid (longBlockers sc r s b) =
        liftGrid sc.grid (longBlockers sc r s a ∩ longBlockers sc r s b) := by
      ext x
      simp [mem_liftGrid]
    rw [hinter]
    refine le_trans ?_ (hpair a (Finset.mem_toList.mp ha) b (Finset.mem_toList.mp hb) hab)
    apply le_of_eq
    refine Finset.sum_bij (fun x _ => x.val) (fun x hx => (mem_liftGrid _ _ x).mp hx)
      (fun _ _ _ _ h => Subtype.ext h) ?_ (fun _ _ => rfl)
    intro x hx
    exact ⟨⟨x, hSubset hx⟩, (mem_liftGrid _ _ _).mpr hx, rfl⟩
  have hcost := general_overlapCost_le (fun w : sc.grid => sampling sc r s w.val)
    (liftGrid sc.grid takeSet) (roundBlockerSets sc r s openSet) pmax pairCap
    hpmax hpair0 (fun w => hp w.val) hlist
  have hreq_le : ((liftGrid sc.grid takeSet).card : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (liftGrid_card_le sc.grid takeSet).trans htake
  have hlen_le : ((roundBlockerSets sc r s openSet).length : ℝ) ≤ (k : ℝ) := by
    rw [hlen]
    exact_mod_cast hopen
  have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hterm1 : ((roundBlockerSets sc r s openSet).length : ℝ) *
      ((liftGrid sc.grid takeSet).card : ℝ) * (2 * pmax) ≤
      2 * (k : ℝ) ^ 2 * pmax := by
    have hmul : ((roundBlockerSets sc r s openSet).length : ℝ) *
        ((liftGrid sc.grid takeSet).card : ℝ) ≤ (k : ℝ) * (k : ℝ) :=
      mul_le_mul hlen_le hreq_le (Nat.cast_nonneg _) hk_nn
    calc
      ((roundBlockerSets sc r s openSet).length : ℝ) *
          ((liftGrid sc.grid takeSet).card : ℝ) * (2 * pmax)
        ≤ ((k : ℝ) * (k : ℝ)) * (2 * pmax) :=
          mul_le_mul_of_nonneg_right hmul (by positivity)
      _ = 2 * (k : ℝ) ^ 2 * pmax := by ring
  have hterm2 : ((roundBlockerSets sc r s openSet).length : ℝ) ^ 2 * pairCap ≤
      (k : ℝ) ^ 2 * pairCap :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hlen_le 2) hpair0
  exact hcost.trans (add_le_add hterm1 hterm2)

end GeneralOverlapCost

section PairSharedBlockers

theorem directionSize_normalizedDirection_eq_stepSize (a b : Point) :
    directionSize (normalizedDirection a b) = stepSize a b := by
  let dx : ℤ := b.1 - a.1
  let dy : ℤ := b.2 - a.2
  let g : ℕ := displacementGCD a b
  by_cases hg : g = 0
  · have hdx : dx = 0 := Int.gcd_eq_zero_iff.mp hg |>.1
    have hdy : dy = 0 := Int.gcd_eq_zero_iff.mp hg |>.2
    have hnd : normalizedDirection a b = (0, 0) := by
      simp [normalizedDirection, dx, dy, hdx, hdy]
    have hsz : directionSize (dx, dy) = 0 := by
      simp [directionSize, hdx, hdy]
    rw [hnd]
    change directionSize (0, 0) = directionSize (dx, dy) / g
    rw [hsz, Nat.zero_div]
    simp [directionSize]
  · have hxDvd : (g : ℤ) ∣ dx := Int.gcd_dvd_left dx dy
    have hyDvd : (g : ℤ) ∣ dy := Int.gcd_dvd_right dx dy
    have hg_pos : 0 < g := Nat.pos_of_ne_zero hg
    have hnatAbs_div : ∀ z : ℤ, (g : ℤ) ∣ z → (z / (g : ℤ)).natAbs = z.natAbs / g := by
      intro z hz
      have hmul : (z / (g : ℤ)).natAbs * g = z.natAbs := by
        have h1 : (z / (g : ℤ)) * (g : ℤ) = z := Int.ediv_mul_cancel hz
        calc
          (z / (g : ℤ)).natAbs * g = (z / (g : ℤ)).natAbs * (g : ℤ).natAbs := by simp
          _ = ((z / (g : ℤ)) * (g : ℤ)).natAbs := (Int.natAbs_mul _ _).symm
          _ = z.natAbs := by rw [h1]
      exact Nat.eq_div_of_mul_eq_left hg hmul
    have h1 : (dx / (g : ℤ)).natAbs = dx.natAbs / g := hnatAbs_div dx hxDvd
    have h2 : (dy / (g : ℤ)).natAbs = dy.natAbs / g := hnatAbs_div dy hyDvd
    have hmax_div : ∀ u v : ℕ, max (u / g) (v / g) = max u v / g := by
      intro u v
      rcases le_total u v with huv | hvu
      · rw [max_eq_right huv, max_eq_right (Nat.div_le_div_right huv)]
      · rw [max_eq_left hvu, max_eq_left (Nat.div_le_div_right hvu)]
    change max (dx / (g : ℤ)).natAbs (dy / (g : ℤ)).natAbs = max dx.natAbs dy.natAbs / g
    rw [h1, h2, hmax_div]

theorem det_eq_zero_of_three_on_detFromLine {a d x u v : Point}
    (hd : d ≠ (0, 0)) (hx : detFromLine a d x = 0)
    (hu : detFromLine a d u = 0) (hv : detFromLine a d v = 0) :
    det x u v = 0 := by
  have hd_nz : d.1 ≠ 0 ∨ d.2 ≠ 0 := by
    by_contra h
    push Not at h
    exact hd (Prod.ext h.1 h.2)
  have h1 : d.1 * (x.2 - a.2) - d.2 * (x.1 - a.1) = 0 := hx
  have h2 : d.1 * (u.2 - a.2) - d.2 * (u.1 - a.1) = 0 := hu
  have h3 : d.1 * (v.2 - a.2) - d.2 * (v.1 - a.1) = 0 := hv
  have hdx : d.1 * det x u v = 0 := by
    unfold det
    linear_combination (v.1 - u.1) * h1 + (x.1 - v.1) * h2 + (u.1 - x.1) * h3
  have hdy : d.2 * det x u v = 0 := by
    unfold det
    linear_combination (v.2 - u.2) * h1 + (x.2 - v.2) * h2 + (u.2 - x.2) * h3
  rcases hd_nz with hd1 | hd2
  · exact (mul_eq_zero.mp hdx).resolve_left hd1
  · exact (mul_eq_zero.mp hdy).resolve_left hd2

theorem lineVertices_inter_raw_card_le_one_of_isOpen {grid s_raw : Finset Point} {a d x₀ : Point}
    (hd : d ≠ (0, 0)) (hOpen : OpenFlipWitness.IsOpen (s_raw : Set Point) x₀)
    (hx₀ : detFromLine a d x₀ = 0) :
    (lineVertices grid a d ∩ s_raw).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun u hu v hv => ?_
  by_contra huv
  obtain ⟨huL, huR⟩ := Finset.mem_inter.mp hu
  obtain ⟨hvL, hvR⟩ := Finset.mem_inter.mp hv
  have hdet0 := det_eq_zero_of_three_on_detFromLine hd hx₀
    (Finset.mem_filter.mp huL).2 (Finset.mem_filter.mp hvL).2
  exact hOpen.2 u huR v hvR huv hdet0

theorem lineVertices_grid_eq_g2Line (n : ℕ) {a b d : Point}
    (hab : a ≠ b) (hd_ne : d ≠ (0, 0)) (hd_det : detFromLine a d b = 0) :
    lineVertices (RawNibbleTarget.grid n) a d = g2Line n (a, b) := by
  ext y
  simp only [lineVertices, g2Line, Finset.mem_filter]
  exact and_congr_right fun _ =>
    (det_eq_zero_iff_detFromLine_eq_zero hd_ne hab.symm hd_det y).symm

theorem lineVertices_rect_card_div_side_le {n : ℕ} (hn : 1 ≤ n) (rect : Finset Point)
    {a b d : Point} (ha : a ∈ RawNibbleTarget.grid n) (hb : b ∈ RawNibbleTarget.grid n)
    (hab : a ≠ b) (hd_prim : Int.gcd d.1 d.2 = 1) (hd_size : directionSize d = stepSize a b)
    (hd_cut : cutoff0 < directionSize d) :
    ((lineVertices (RawNibbleTarget.grid n ∩ rect) a d).card : ℝ) / (n : ℝ) ≤
      2 / (cutoff0 : ℝ) := by
  let B := lineVertices (RawNibbleTarget.grid n ∩ rect) a d
  have ha_grid : inGrid n a := (RawNibbleTarget.mem_grid_iff n a).mp ha
  have hb_grid : inGrid n b := (RawNibbleTarget.mem_grid_iff n b).mp hb
  have hd_lt : directionSize d < n := by
    rw [hd_size, ← directionSize_normalizedDirection_eq_stepSize]
    exact directionSize_normalizedDirection_lt ha_grid hb_grid hab.symm
  have hstep_eq : PrimitiveLineHarmonic.step d = (directionSize d : ℤ) := by
    simp [PrimitiveLineHarmonic.step, directionSize, Nat.cast_max]
  have hd_pos : 0 < directionSize d := (Nat.zero_le cutoff0).trans_lt hd_cut
  have hstep_pos : 0 < PrimitiveLineHarmonic.step d := by
    rw [hstep_eq]
    exact_mod_cast hd_pos
  have hcard := line_grid_card_mul_step_lt a d n B hd_prim hstep_pos
    (fun w hw => (RawNibbleTarget.mem_grid_iff n w).mp
      (Finset.mem_inter.mp (Finset.mem_filter.mp hw).1).1)
    (fun w hw => (Finset.mem_filter.mp hw).2)
  rw [hstep_eq] at hcard
  have hcardR : (B.card : ℝ) * (directionSize d : ℝ) < (n : ℝ) + (directionSize d : ℝ) := by
    exact_mod_cast hcard
  have hdnR : (directionSize d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hd_lt.le
  have hmul : (B.card : ℝ) * (directionSize d : ℝ) ≤ 2 * (n : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hdR_pos : (0 : ℝ) < (directionSize d : ℝ) := by exact_mod_cast hd_pos
  have hcut_pos : (0 : ℝ) < (cutoff0 : ℝ) := by norm_num [cutoff0]
  have hcut_le : (cutoff0 : ℝ) ≤ (directionSize d : ℝ) := by exact_mod_cast hd_cut.le
  have hdiv1 : (B.card : ℝ) / (n : ℝ) ≤ 2 / (directionSize d : ℝ) := by
    rw [div_le_div_iff₀ hn_pos hdR_pos]
    exact hmul
  have hdiv2 : 2 / (directionSize d : ℝ) ≤ 2 / (cutoff0 : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) hcut_pos hcut_le
  exact hdiv1.trans hdiv2

/-- Unified round-`r` cap on `2 * sampling` over `longBlockers a ∩ longBlockers b`. -/
noncomputable def certifiedPairCap (n r : ℕ) : ℝ :=
  2 * (certifiedSchedule cutoff0 eta0 n).increment r *
      ((1 + eta0 / 100) * (2 / (cutoff0 : ℝ)) + (n : ℝ) ^ (-(eta0 / 4)) + (n : ℝ) ^ (-(eta0 / 8))) +
    2 * (n : ℝ) ^ (eta0 / 2) * (n : ℝ) ^ (-(11 * eta0 / 10))

theorem certifiedPairCap_nonneg (n r : ℕ) : 0 ≤ certifiedPairCap n r := by
  have hinc := certifiedSchedule_increment_nonneg_all n r
  unfold certifiedPairCap
  have hk : 0 ≤ (1 + eta0 / 100 : ℝ) := by norm_num [eta0]
  positivity

theorem sampling_bound_of_reachable (n r : ℕ) (s : State) (hn : 1 ≤ n)
    (hr_reach : Reachable (certifiedSchedule cutoff0 eta0 n) r 0 initial s)
    (hComp : 0 < r → ∀ w ∈ candidates (certifiedSchedule cutoff0 eta0 n) r s,
      (n : ℝ) ^ (-((249 : ℝ) / 250) - eta0 / 10) ≤
        compensator (certifiedSchedule cutoff0 eta0 n) r s w) :
    ∀ x : Point, 0 ≤ sampling (certifiedSchedule cutoff0 eta0 n) r s x ∧
      sampling (certifiedSchedule cutoff0 eta0 n) r s x ≤ (n : ℝ) ^ (-(11 * eta0 / 10)) := by
  let sc := certifiedSchedule cutoff0 eta0 n
  have hinc : 0 ≤ sc.increment r := certifiedSchedule_increment_nonneg_all n r
  have hshort : ∀ v, 0 ≤ sc.shortSurvival r v := certifiedSchedule_shortSurvival_nonneg n r
  have hlong := reachable_longSurvival_nonneg sc r 0 initial s hr_reach (fun _ => zero_le_one)
  have hside : sc.side = n := certifiedSchedule_side_eq cutoff0 eta0 n
  have hnR : (1 : ℝ) ≤ (sc.side : ℝ) := by rw [hside]; exact_mod_cast hn
  have hinc_le : sc.increment r ≤ (sc.side : ℝ) ^ (-eta0 / 5) := by
    rw [hside]
    exact certifiedSchedule_increment_le cutoff0 eta0 n r hn
  have hG4 : ∀ v ∈ candidates sc r s,
      (sc.side : ℝ) ^ (-((249 : ℝ) / 250) - eta0 / 10) ≤ compensator sc r s v := by
    rw [hside]
    cases r with
    | zero =>
      intro v _
      have hs0 : s = initial := hr_reach
      have hsc : sc = schedule (certifiedPlan cutoff0 eta0 n) := (schedule_certifiedPlan_eq n).symm
      rw [hs0, hsc, schedule_compensator_initial]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by norm_num [eta0])
    | succ r' => exact hComp (Nat.succ_pos r')
  have hcap := G4_sampling_cap sc r s hnR eta0_pos alpha_le_one_sub_eta0 hinc_le hG4
  rw [hside] at hcap
  intro x
  refine ⟨sampling_nonneg sc r s x hinc (hshort x) (hlong x), ?_⟩
  by_cases hx : x ∈ sc.grid
  · exact hcap ⟨x, hx⟩
  · have hnc : x ∉ candidates sc r s := fun h => hx ((mem_candidates_iff sc r s x).mp h).1
    have hzero : sampling sc r s x = 0 := by simp [sampling, hnc]
    rw [hzero]
    positivity

theorem shared_longBlockers_pair_sum_le (n r : ℕ) (s : State) (hn : 1 ≤ n)
    (hr_reach : Reachable (certifiedSchedule cutoff0 eta0 n) r 0 initial s)
    (hComp : 0 < r → ∀ w ∈ candidates (certifiedSchedule cutoff0 eta0 n) r s,
      (n : ℝ) ^ (-((249 : ℝ) / 250) - eta0 / 10) ≤
        compensator (certifiedSchedule cutoff0 eta0 n) r s w)
    (hG3 : 0 < r → ∀ v ∈ RawNibbleTarget.grid n,
      ∀ d ∈ (shortDirections (aStar0 n)).filter (fun d => cutoff0 < directionSize d),
        (lineVertices (certifiedPlan cutoff0 eta0 n).grid v d ∩ s.raw).card ≤ 1 →
        hittingWeight (certifiedSchedule cutoff0 eta0 n) r s
            (lineVertices (certifiedPlan cutoff0 eta0 n).grid v d) ≤
          (1 + eta0 / 100) * ((lineVertices ((certifiedPlan cutoff0 eta0 n).grid ∩
              (certifiedPlan cutoff0 eta0 n).rectangle r) v d).card : ℝ) /
              (certifiedPlan cutoff0 eta0 n).side + (n : ℝ) ^ (-(eta0 / 4)))
    (hG2line : 0 < r → ∀ pq ∈ g2Checks n, aStar0 n < stepSize pq.1 pq.2 →
      hittingWeight (certifiedSchedule cutoff0 eta0 n) r s (g2Line n pq) ≤
        (n : ℝ) ^ (-(eta0 / 8)))
    (hYov : 0 < r → ∀ pq ∈ g2Checks n, pq.1 ≠ pq.2 →
      ((rawOverlap (certifiedSchedule cutoff0 eta0 n) s pq.1 pq.2).card : ℝ) ≤
        (n : ℝ) ^ (eta0 / 2))
    {a b : Point} (ha : a ∈ RawNibbleTarget.grid n) (hb : b ∈ RawNibbleTarget.grid n)
    (hab : a ≠ b) :
    (∑ x ∈ longBlockers (certifiedSchedule cutoff0 eta0 n) r s a ∩
        longBlockers (certifiedSchedule cutoff0 eta0 n) r s b,
      2 * sampling (certifiedSchedule cutoff0 eta0 n) r s x) ≤
      certifiedPairCap n r := by
  let sc := certifiedSchedule cutoff0 eta0 n
  cases r with
  | zero =>
    have hs0 : s = initial := hr_reach
    have hempty : longBlockers sc 0 s a = ∅ := by
      ext x
      simp only [longBlockers, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _ _ _ hcard
      have hw : witnesses s a x = ∅ := by
        ext z
        simp [witnesses, hs0, initial]
      rw [hw, Finset.card_empty] at hcard
      omega
    rw [hempty, Finset.empty_inter, Finset.sum_empty]
    exact certifiedPairCap_nonneg n 0
  | succ r' =>
    have hr_pos : 0 < r' + 1 := Nat.succ_pos r'
    let S := longBlockers sc (r' + 1) s a ∩ longBlockers sc (r' + 1) s b
    have hsamp := sampling_bound_of_reachable n (r' + 1) s hn hr_reach hComp
    have hp_nn : ∀ x, 0 ≤ sampling sc (r' + 1) s x := fun x => (hsamp x).1
    have hp_le : ∀ x, sampling sc (r' + 1) s x ≤ (n : ℝ) ^ (-(11 * eta0 / 10)) :=
      fun x => (hsamp x).2
    rw [← Finset.sum_filter_add_sum_filter_not S (fun x => det a b x = 0)]
    have hoff_card : (S.filter (fun x => ¬ det a b x = 0)).card ≤
        (rawOverlap sc s a b).card := by
      have hsub :
          (S.filter (fun x => ¬ det a b x = 0)).attach.image
            (fun x => (⟨x.1, longBlockers_subset_grid sc (r' + 1) s a
              (Finset.mem_inter.mp (Finset.mem_filter.mp x.2).1).1⟩ : sc.grid)) ⊆
            rawOverlap sc s a b := by
        intro z hz
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨hxS, hdet⟩ := Finset.mem_filter.mp x.2
        obtain ⟨hxa, hxb⟩ := Finset.mem_inter.mp hxS
        have hlift_mem : (⟨x.1, longBlockers_subset_grid sc (r' + 1) s a hxa⟩ : sc.grid) ∈
            (liftGrid sc.grid (longBlockers sc (r' + 1) s a) ∩
              liftGrid sc.grid (longBlockers sc (r' + 1) s b)).filter
                (fun w => det a b w.val ≠ 0) :=
          Finset.mem_filter.mpr
            ⟨Finset.mem_inter.mpr ⟨(mem_liftGrid _ _ _).mpr hxa, (mem_liftGrid _ _ _).mpr hxb⟩,
              hdet⟩
        exact offLine_longBlockers_subset_rawOverlap sc (r' + 1) s a b hlift_mem
      have hinj : Function.Injective (fun x : S.filter (fun x => ¬ det a b x = 0) =>
          (⟨x.1, longBlockers_subset_grid sc (r' + 1) s a
            (Finset.mem_inter.mp (Finset.mem_filter.mp x.2).1).1⟩ : sc.grid)) := by
        intro x y hxy
        exact Subtype.ext (congrArg (Subtype.val : sc.grid → Point) hxy)
      calc
        (S.filter (fun x => ¬ det a b x = 0)).card
          = (S.filter (fun x => ¬ det a b x = 0)).attach.card := by rw [Finset.card_attach]
        _ = ((S.filter (fun x => ¬ det a b x = 0)).attach.image _).card := by
            rw [Finset.card_image_of_injective _ hinj]
        _ ≤ (rawOverlap sc s a b).card := Finset.card_le_card hsub
    have hab_checks : (a, b) ∈ g2Checks n := Finset.mem_product.mpr ⟨ha, hb⟩
    have hoff_sum :
        (∑ x ∈ S.filter (fun x => ¬ det a b x = 0), 2 * sampling sc (r' + 1) s x) ≤
          2 * (n : ℝ) ^ (eta0 / 2) * (n : ℝ) ^ (-(11 * eta0 / 10)) := by
      have hyov := hYov hr_pos (a, b) hab_checks hab
      have hcard_cast : ((S.filter (fun x => ¬ det a b x = 0)).card : ℝ) ≤
          ((rawOverlap sc s a b).card : ℝ) := by exact_mod_cast hoff_card
      have hcardR : ((S.filter (fun x => ¬ det a b x = 0)).card : ℝ) ≤ (n : ℝ) ^ (eta0 / 2) :=
        hcard_cast.trans hyov
      calc
        ∑ x ∈ S.filter (fun x => ¬ det a b x = 0), 2 * sampling sc (r' + 1) s x
          ≤ ∑ _x ∈ S.filter (fun x => ¬ det a b x = 0), 2 * (n : ℝ) ^ (-(11 * eta0 / 10)) :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hp_le x) (by norm_num)
        _ = ((S.filter (fun x => ¬ det a b x = 0)).card : ℝ) * (2 * (n : ℝ) ^ (-(11 * eta0 / 10))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (n : ℝ) ^ (eta0 / 2) * (2 * (n : ℝ) ^ (-(11 * eta0 / 10))) :=
            mul_le_mul_of_nonneg_right hcardR (by positivity)
        _ = 2 * (n : ℝ) ^ (eta0 / 2) * (n : ℝ) ^ (-(11 * eta0 / 10)) := by ring
    have hon_sum :
        (∑ x ∈ S.filter (fun x => det a b x = 0), 2 * sampling sc (r' + 1) s x) ≤
          2 * sc.increment (r' + 1) *
            ((1 + eta0 / 100) * (2 / (cutoff0 : ℝ)) + (n : ℝ) ^ (-(eta0 / 4)) +
              (n : ℝ) ^ (-(eta0 / 8))) := by
      have hinc_nn : 0 ≤ sc.increment (r' + 1) := certifiedSchedule_increment_nonneg_all n (r' + 1)
      by_cases hne : (S.filter (fun x => det a b x = 0)).Nonempty
      · obtain ⟨x₀, hx₀⟩ := hne
        obtain ⟨hx₀S, hx₀_det⟩ := Finset.mem_filter.mp hx₀
        have hx₀a := (Finset.mem_inter.mp hx₀S).1
        obtain ⟨hx₀C, hx₀_ne, hx₀_long, _⟩ := Finset.mem_filter.mp hx₀a
        have hx₀_open : OpenFlipWitness.IsOpen (s.raw : Set Point) x₀ :=
          ((mem_candidates_iff sc (r' + 1) s x₀).mp hx₀C).2.2
        have hx₀_cut : cutoff0 < stepSize a x₀ :=
          (certifiedSchedule_longDirection_iff n a x₀).mp hx₀_long
        have hstep_eq : stepSize a b = stepSize a x₀ :=
          stepSize_eq_of_det_zero hab hx₀_ne.symm hx₀_det
        have hstep_cut : cutoff0 < stepSize a b := hstep_eq ▸ hx₀_cut
        obtain ⟨d, hd_mem, hd_size_nd, hd_det⟩ := canonical_dir_of_pair a b hab.symm
        obtain ⟨_, hd_gcd, hd_orient⟩ := NibbleMedDirectionBudget.mem_shortDirections_iff.mp hd_mem
        have hd_ne : d ≠ (0, 0) := by
          intro h0
          rw [h0] at hd_gcd
          norm_num at hd_gcd
        have hd_size : directionSize d = stepSize a b := by
          rw [hd_size_nd, directionSize_normalizedDirection_eq_stepSize]
        have hd_cut : cutoff0 < directionSize d := hd_size ▸ hstep_cut
        have hx₀_detFrom : detFromLine a d x₀ = 0 :=
          (det_eq_zero_iff_detFromLine_eq_zero hd_ne hab.symm hd_det x₀).mp hx₀_det
        have hS_on_sub : S.filter (fun x => det a b x = 0) ⊆
            candidates sc (r' + 1) s ∩ lineVertices sc.grid a d := by
          intro x hx
          obtain ⟨hxS, hxdet⟩ := Finset.mem_filter.mp hx
          have hxC : x ∈ candidates sc (r' + 1) s :=
            (Finset.mem_filter.mp (Finset.mem_inter.mp hxS).1).1
          have hxG : x ∈ sc.grid := ((mem_candidates_iff sc (r' + 1) s x).mp hxC).1
          have hx_df : detFromLine a d x = 0 :=
            (det_eq_zero_iff_detFromLine_eq_zero hd_ne hab.symm hd_det x).mp hxdet
          exact Finset.mem_inter.mpr ⟨hxC, Finset.mem_filter.mpr ⟨hxG, hx_df⟩⟩
        have hsum_hw :
            (∑ x ∈ S.filter (fun x => det a b x = 0), 2 * sampling sc (r' + 1) s x) ≤
              2 * sc.increment (r' + 1) *
                hittingWeight sc (r' + 1) s (lineVertices sc.grid a d) := by
          rw [← Finset.mul_sum]
          have h1 : (∑ x ∈ S.filter (fun x => det a b x = 0), sampling sc (r' + 1) s x) ≤
              ∑ x ∈ candidates sc (r' + 1) s ∩ lineVertices sc.grid a d,
                sampling sc (r' + 1) s x :=
            Finset.sum_le_sum_of_subset_of_nonneg hS_on_sub fun x _ _ => hp_nn x
          have h2 := h1.trans (sum_sampling_eligible_le_increment_mul_hittingWeight sc (r' + 1) s
            (lineVertices sc.grid a d))
          calc
            2 * ∑ x ∈ S.filter (fun x => det a b x = 0), sampling sc (r' + 1) s x
              ≤ 2 * (sc.increment (r' + 1) *
                  hittingWeight sc (r' + 1) s (lineVertices sc.grid a d)) :=
                mul_le_mul_of_nonneg_left h2 (by norm_num)
            _ = 2 * sc.increment (r' + 1) *
                  hittingWeight sc (r' + 1) s (lineVertices sc.grid a d) := by ring
        have hhw_cap :
            hittingWeight sc (r' + 1) s (lineVertices sc.grid a d) ≤
              (1 + eta0 / 100) * (2 / (cutoff0 : ℝ)) + (n : ℝ) ^ (-(eta0 / 4)) +
                (n : ℝ) ^ (-(eta0 / 8)) := by
          have hgrid_sc : sc.grid = RawNibbleTarget.grid n :=
            certifiedSchedule_grid_eq cutoff0 eta0 n
          have hgrid_pl : (certifiedPlan cutoff0 eta0 n).grid = RawNibbleTarget.grid n :=
            certifiedPlan_grid_eq cutoff0 eta0 n
          have hside_pl : (certifiedPlan cutoff0 eta0 n).side = n :=
            certifiedPlan_side_eq cutoff0 eta0 n
          by_cases hle : directionSize d ≤ aStar0 n
          · have hd_med : d ∈ (shortDirections (aStar0 n)).filter
                (fun d => cutoff0 < directionSize d) :=
              Finset.mem_filter.mpr
                ⟨NibbleMedDirectionBudget.mem_shortDirections_iff.mpr ⟨hle, hd_gcd, hd_orient⟩,
                  hd_cut⟩
            have hcard : (lineVertices (certifiedPlan cutoff0 eta0 n).grid a d ∩ s.raw).card ≤ 1 :=
              lineVertices_inter_raw_card_le_one_of_isOpen hd_ne hx₀_open hx₀_detFrom
            have hg3 := hG3 hr_pos a ha d hd_med hcard
            rw [hgrid_pl, hside_pl] at hg3
            have hdiv_le := lineVertices_rect_card_div_side_le hn
              ((certifiedPlan cutoff0 eta0 n).rectangle (r' + 1)) ha hb hab hd_gcd hd_size hd_cut
            have hk_nn : 0 ≤ (1 + eta0 / 100 : ℝ) := by norm_num [eta0]
            have hmain_le :
                (1 + eta0 / 100) * ((lineVertices (RawNibbleTarget.grid n ∩
                  (certifiedPlan cutoff0 eta0 n).rectangle (r' + 1)) a d).card : ℝ) / (n : ℝ) ≤
                  (1 + eta0 / 100) * (2 / (cutoff0 : ℝ)) := by
              rw [mul_div_assoc]
              exact mul_le_mul_of_nonneg_left hdiv_le hk_nn
            rw [hgrid_sc]
            linarith [show (0 : ℝ) ≤ (n : ℝ) ^ (-(eta0 / 8)) by positivity]
          · have hstep_gt : aStar0 n < stepSize a b := hd_size ▸ lt_of_not_ge hle
            have hg2 := hG2line hr_pos (a, b) hab_checks hstep_gt
            rw [hgrid_sc, lineVertices_grid_eq_g2Line n hab hd_ne hd_det]
            have hk_nn : 0 ≤ (1 + eta0 / 100) * (2 / (cutoff0 : ℝ)) := by
              have : 0 ≤ (1 + eta0 / 100 : ℝ) := by norm_num [eta0]
              positivity
            linarith [show (0 : ℝ) ≤ (n : ℝ) ^ (-(eta0 / 4)) by positivity]
        exact hsum_hw.trans (mul_le_mul_of_nonneg_left hhw_cap (by positivity))
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
        have hk : 0 ≤ (1 + eta0 / 100 : ℝ) := by norm_num [eta0]
        positivity
    exact (add_le_add hon_sum hoff_sum).trans_eq rfl

noncomputable def certifiedHoverlapCap (k : ℕ) : ℝ :=
  2 * (k : ℝ) ^ 2 * B0 * ((1 + eta0 / 100) * (2 / (cutoff0 : ℝ)) + 2) + 4 * (k : ℝ) ^ 2

theorem certifiedHoverlapCap_nonneg (k : ℕ) : 0 ≤ certifiedHoverlapCap k := by
  unfold certifiedHoverlapCap
  have hB0 : 0 ≤ B0 := B0_nonneg
  have hk : 0 ≤ (1 + eta0 / 100 : ℝ) := by norm_num [eta0]
  positivity

theorem certified_general_hoverlap_sum_le (k : ℕ) :
    ∀ᶠ n in atTop, ∀ t < certifiedRounds eta0 n,
      (∑ r ∈ Finset.range (t + 1),
        (2 * (k : ℝ) ^ 2 * (n : ℝ) ^ (-(11 * eta0 / 10)) +
          (k : ℝ) ^ 2 * certifiedPairCap n r)) ≤
        certifiedHoverlapCap k := by
  have hlim : Tendsto (fun n : ℕ =>
      ∑ _t ∈ Finset.range (certifiedRounds eta0 n),
        ((n : ℝ) ^ (-(6 * eta0 / 10)) + 0 + 0 + 0)) atTop (𝓝 0) :=
    certified_round_budget_tendsto_zero (η := eta0) (C := 1) (b := 6 * eta0 / 10)
      eta0_pos zero_le_one (by norm_num [eta0])
      (fun n _ => (n : ℝ) ^ (-(6 * eta0 / 10))) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
      (Eventually.of_forall fun n _ _ => by positivity)
      (Eventually.of_forall fun n _ _ => by simp only [add_zero, one_mul, le_rfl])
  have hsmall : ∀ᶠ n in atTop, (certifiedRounds eta0 n : ℝ) * (n : ℝ) ^ (-(6 * eta0 / 10)) ≤ 1 := by
    refine (hlim.eventually (gt_mem_nhds zero_lt_one)).mono fun n hn => ?_
    simpa only [add_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul] using hn.le
  filter_upwards [eventually_ge_atTop (1 : ℕ), hsmall] with n hn1 hR_le t ht
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn1)
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have ht_le : ((t + 1 : ℕ) : ℝ) ≤ (certifiedRounds eta0 n : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt ht
  have hp11_le : (n : ℝ) ^ (-(11 * eta0 / 10)) ≤ (n : ℝ) ^ (-(6 * eta0 / 10)) :=
    Real.rpow_le_rpow_of_exponent_le hnR (by norm_num [eta0])
  have hprod_eq : (n : ℝ) ^ (eta0 / 2) * (n : ℝ) ^ (-(11 * eta0 / 10)) =
      (n : ℝ) ^ (-(6 * eta0 / 10)) := by
    rw [← Real.rpow_add hn_pos]
    congr 1
    ring
  have hp4_le : (n : ℝ) ^ (-(eta0 / 4)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hnR (by norm_num [eta0])
  have hp8_le : (n : ℝ) ^ (-(eta0 / 8)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hnR (by norm_num [eta0])
  have hcoef_le : (1 + eta0 / 100) * (2 / (cutoff0 : ℝ)) + (n : ℝ) ^ (-(eta0 / 4)) +
      (n : ℝ) ^ (-(eta0 / 8)) ≤ (1 + eta0 / 100) * (2 / (cutoff0 : ℝ)) + 2 := by linarith
  have hsum_inc :
      (∑ r ∈ Finset.range (t + 1), (certifiedSchedule cutoff0 eta0 n).increment r) ≤ B0 :=
    certifiedSchedule_prefix_increment_le_B0 n (t + 1) hn1
  have hterm_le : ∀ r,
      2 * (k : ℝ) ^ 2 * (n : ℝ) ^ (-(11 * eta0 / 10)) + (k : ℝ) ^ 2 * certifiedPairCap n r ≤
        2 * (k : ℝ) ^ 2 * ((1 + eta0 / 100) * (2 / (cutoff0 : ℝ)) + 2) *
            (certifiedSchedule cutoff0 eta0 n).increment r +
          4 * (k : ℝ) ^ 2 * (n : ℝ) ^ (-(6 * eta0 / 10)) := by
    intro r
    have hinc_nn := certifiedSchedule_increment_nonneg_all n r
    have h2prod : 2 * (n : ℝ) ^ (eta0 / 2) * (n : ℝ) ^ (-(11 * eta0 / 10)) =
        2 * (n : ℝ) ^ (-(6 * eta0 / 10)) := by rw [mul_assoc, hprod_eq]
    unfold certifiedPairCap
    rw [h2prod]
    have h1 : (k : ℝ) ^ 2 * (2 * (certifiedSchedule cutoff0 eta0 n).increment r *
        ((1 + eta0 / 100) * (2 / (cutoff0 : ℝ)) + (n : ℝ) ^ (-(eta0 / 4)) +
          (n : ℝ) ^ (-(eta0 / 8)))) ≤
        2 * (k : ℝ) ^ 2 * ((1 + eta0 / 100) * (2 / (cutoff0 : ℝ)) + 2) *
          (certifiedSchedule cutoff0 eta0 n).increment r := by
      have hm := mul_le_mul_of_nonneg_left hcoef_le (mul_nonneg (sq_nonneg (k : ℝ))
        (mul_nonneg zero_le_two hinc_nn))
      linarith [hm]
    have h2 : 2 * (k : ℝ) ^ 2 * (n : ℝ) ^ (-(11 * eta0 / 10)) ≤
        2 * (k : ℝ) ^ 2 * (n : ℝ) ^ (-(6 * eta0 / 10)) :=
      mul_le_mul_of_nonneg_left hp11_le (by positivity)
    linarith [h1, h2]
  calc
    ∑ r ∈ Finset.range (t + 1),
        (2 * (k : ℝ) ^ 2 * (n : ℝ) ^ (-(11 * eta0 / 10)) + (k : ℝ) ^ 2 * certifiedPairCap n r)
      ≤ ∑ r ∈ Finset.range (t + 1),
          (2 * (k : ℝ) ^ 2 * ((1 + eta0 / 100) * (2 / (cutoff0 : ℝ)) + 2) *
              (certifiedSchedule cutoff0 eta0 n).increment r +
            4 * (k : ℝ) ^ 2 * (n : ℝ) ^ (-(6 * eta0 / 10))) :=
        Finset.sum_le_sum fun r _ => hterm_le r
    _ = 2 * (k : ℝ) ^ 2 * ((1 + eta0 / 100) * (2 / (cutoff0 : ℝ)) + 2) *
            (∑ r ∈ Finset.range (t + 1), (certifiedSchedule cutoff0 eta0 n).increment r) +
          4 * (k : ℝ) ^ 2 * (((t + 1 : ℕ) : ℝ) * (n : ℝ) ^ (-(6 * eta0 / 10))) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
        ring
    _ ≤ 2 * (k : ℝ) ^ 2 * ((1 + eta0 / 100) * (2 / (cutoff0 : ℝ)) + 2) * B0 +
          4 * (k : ℝ) ^ 2 * 1 := by
        have hk2 : 0 ≤ (1 + eta0 / 100 : ℝ) := by norm_num [eta0]
        have hpart1 : 2 * (k : ℝ) ^ 2 * ((1 + eta0 / 100) * (2 / (cutoff0 : ℝ)) + 2) *
            (∑ r ∈ Finset.range (t + 1), (certifiedSchedule cutoff0 eta0 n).increment r) ≤
            2 * (k : ℝ) ^ 2 * ((1 + eta0 / 100) * (2 / (cutoff0 : ℝ)) + 2) * B0 :=
          mul_le_mul_of_nonneg_left hsum_inc (by positivity)
        have hpart2 : ((t + 1 : ℕ) : ℝ) * (n : ℝ) ^ (-(6 * eta0 / 10)) ≤ 1 :=
          (mul_le_mul_of_nonneg_right ht_le (by positivity)).trans hR_le
        exact add_le_add hpart1 (mul_le_mul_of_nonneg_left hpart2 (by positivity))
    _ = certifiedHoverlapCap k := by unfold certifiedHoverlapCap; ring

end PairSharedBlockers

end NibbleG1G2OverlapClosure

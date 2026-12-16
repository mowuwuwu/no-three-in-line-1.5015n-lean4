import NibbleCertifiedG4Active
import NibbleGammaSystem

open GridLineSupports RawNibbleProcess NibbleClockWeights NibbleGammaSystem
open NibbleCertifiedG4Closure NibbleCertifiedDiscreteRadon NibbleCertifiedLineLoad
open NibbleCertifiedG4Active NibbleConcreteG1G2G3G4Defs NibbleMedInputs
open NibbleLogCompensatorBound NibbleGammaEventOne CertificateScheduleSetup
open CertificateLeafPartition CertificateRectangleSchedule CertificatePrefixAlpha CertificateHybridVerifier
open CertificateLeafCover
open Filter
open scoped BigOperators Classical Topology

namespace NibbleCertifiedLongExposure

noncomputable def longNeighborhoodWeight (sc : Schedule) (j : ℕ) (st : State)
    (A : ℕ) (v : Point) : ℝ :=
  hittingWeight sc j st (activeLongNeighborhood sc j st A v (sc.rectangle j))

/-- The ordered off-diagonal pair count in the two round rectangles. -/
def roundLinePairs (plan : Plan) (v d : Point) (i j : ℕ) : Finset (Point × Point) :=
  ((lineVertices (plan.grid ∩ plan.rectangle i) v d).product
    (lineVertices (plan.grid ∩ plan.rectangle j) v d)).filter
    (fun p => p.1 ≠ v ∧ p.2 ≠ v ∧ p.1 ≠ p.2)

noncomputable def discreteLongNeighborhoodAt (plan : Plan) (A : ℕ) (v : Point) (t target : ℕ) : ℝ :=
  ∑ d ∈ (shortDirections plan.side).filter (fun d => A < directionSize d),
    ∑ i ∈ Finset.range t, plan.increment i * ((roundLinePairs plan v d i target).card : ℝ) / (plan.side : ℝ) ^ 2

noncomputable abbrev discreteLongNeighborhood (plan : Plan) (A : ℕ) (v : Point) (j : ℕ) : ℝ :=
  discreteLongNeighborhoodAt plan A v j j

noncomputable def discreteLongPairWeight (plan : Plan) (A : ℕ) (v : Point) (i target : ℕ) : ℝ :=
  ∑ d ∈ (shortDirections plan.side).filter (fun d => A < directionSize d),
    ((roundLinePairs plan v d i target).card : ℝ) / (plan.side : ℝ) ^ 2

theorem discreteLongNeighborhoodAt_zero (plan : Plan) (A : ℕ) (v : Point) (target : ℕ) :
    discreteLongNeighborhoodAt plan A v 0 target = 0 := by
  simp [discreteLongNeighborhoodAt]

theorem discreteLongNeighborhoodAt_succ (plan : Plan) (A : ℕ) (v : Point) (t target : ℕ) :
    discreteLongNeighborhoodAt plan A v (t + 1) target =
      discreteLongNeighborhoodAt plan A v t target + plan.increment t * discreteLongPairWeight plan A v t target := by
  unfold discreteLongNeighborhoodAt discreteLongPairWeight
  simp only [Finset.sum_range_succ, Finset.sum_add_distrib, Finset.mul_sum, mul_div_assoc]

theorem roundLinePairs_le_product (plan : Plan) (v d : Point) (i j : ℕ) :
    (roundLinePairs plan v d i j).card ≤
      (lineVertices (plan.grid ∩ plan.rectangle i) v d).card *
        (lineVertices (plan.grid ∩ plan.rectangle j) v d).card := by
  unfold roundLinePairs
  exact Finset.card_filter_le _ _ |>.trans_eq (Finset.card_product ..)

theorem longBlockers_sum_le_increment_mul (sc : Schedule) (j : ℕ) (st : State)
    (A : ℕ) (v : Point)
    (hdir : ∀ w, A < stepSize v w → sc.longDirection v w) :
    (∑ w ∈ longLongBlockers sc j st A v, sampling sc j st w) ≤
      sc.increment j * longNeighborhoodWeight sc j st A v := by
  have he : activeLongNeighborhood sc j st A v (sc.rectangle j) = longLongBlockers sc j st A v := by
    ext w
    simp only [activeLongNeighborhood, openInRectangle_current, longLongBlockers, longBlockers, Finset.mem_filter]
    exact ⟨fun ⟨hw, hn, ha, hcard⟩ => ⟨⟨hw, hn, hdir w ha, hcard⟩, ha⟩,
      fun ⟨⟨hw, hn, _, hcard⟩, ha⟩ => ⟨hw, hn, ha, hcard⟩⟩
  have hsub : longLongBlockers sc j st A v ⊆ candidates sc j st := by
    intro w hw
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).1
  unfold longNeighborhoodWeight hittingWeight eligible
  rw [he, Finset.inter_eq_right.mpr hsub, Finset.mul_sum]
  refine Finset.sum_le_sum fun w hw => ?_
  simp [sampling, hsub hw, div_eq_mul_inv]

/-- The weighted long-neighborhood estimate required at a round start.
Multiplying by the round increment gives the discrete cross-load envelope. -/
def longNeighborhoodBound (plan : Plan) (j : ℕ) (st : State)
    (A : ℕ) (v : Point) (err : ℝ) : Prop :=
  plan.increment j * longNeighborhoodWeight (schedule plan) j st A v ≤
    (∑ d ∈ (shortDirections plan.side).filter (fun d => A < directionSize d),
      lineLoadStep plan j v d * load plan v d j) + plan.increment j * err

theorem longNeighborhoodBound_of_discrete (plan : Plan) (j A : ℕ) (st : State)
    (v : Point) (err : ℝ) (hinc : ∀ i ≤ j, 0 ≤ plan.increment i)
    (hD : longNeighborhoodWeight (schedule plan) j st A v ≤ discreteLongNeighborhood plan A v j + err) :
    longNeighborhoodBound plan j st A v err := by
  unfold longNeighborhoodBound
  refine (mul_le_mul_of_nonneg_left hD (hinc j le_rfl)).trans ?_
  rw [mul_add]
  apply add_le_add_left
  unfold discreteLongNeighborhood discreteLongNeighborhoodAt
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun d _ => ?_
  rw [← lineLoadStep_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hci := hinc i (Finset.mem_range.mp hi).le
  have hcard : ((roundLinePairs plan v d i j).card : ℝ) ≤
      ((lineVertices (plan.grid ∩ plan.rectangle i) v d).card : ℝ) *
        ((lineVertices (plan.grid ∩ plan.rectangle j) v d).card : ℝ) := by
    exact_mod_cast roundLinePairs_le_product plan v d i j
  refine (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcard hci) (sq_nonneg _))
    (hinc j le_rfl)).trans_eq ?_
  unfold lineLoadStep
  ring

theorem long_exposure_le_square_load (plan : Plan) (q A : ℕ) (v : Point)
    (states : ℕ → State) (err : ℝ) (hA : plan.cutoff ≤ A)
    (hD : ∀ j < q, longNeighborhoodBound plan j (states j) A v err) :
    (∑ j ∈ Finset.range q,
      ∑ w ∈ longLongBlockers (schedule plan) j (states j) A v,
        sampling (schedule plan) j (states j) w) ≤
      (1 / 2 : ℝ) * (∑ d ∈ (shortDirections plan.side).filter (fun d => A < directionSize d),
        load plan v d q ^ 2) + (∑ j ∈ Finset.range q, plan.increment j) * err := by
  let D := (shortDirections plan.side).filter (fun d => A < directionSize d)
  calc
    _ ≤ ∑ j ∈ Finset.range q, ((∑ d ∈ D,
          lineLoadStep plan j v d * load plan v d j) + plan.increment j * err) := by
      refine Finset.sum_le_sum fun j hj => ?_
      exact (longBlockers_sum_le_increment_mul _ _ _ _ _ (fun w hw => hA.trans_lt hw)).trans
        (hD j (Finset.mem_range.mp hj))
    _ = (∑ d ∈ D, ∑ j ∈ Finset.range q,
          lineLoadStep plan j v d * load plan v d j) + (∑ j ∈ Finset.range q, plan.increment j) * err := by
      rw [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.range q) (t := D), Finset.sum_mul]
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply add_le_add_left
      refine Finset.sum_le_sum fun d _ => ?_
      let c := fun j => lineLoadStep plan j v d
      have he : (∑ j ∈ Finset.range q, c j * load plan v d j) =
          ∑ j ∈ Finset.range q, ∑ i ∈ Finset.range q, if i < j then c i * c j else 0 := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hf : (Finset.range q).filter (· < j) = Finset.range j := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_range]
          exact ⟨And.right, fun hij => ⟨hij.trans (Finset.mem_range.mp hj), hij⟩⟩
        rw [← lineLoadStep_sum, Finset.mul_sum, ← Finset.sum_filter, hf]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [he, Finset.sum_comm]
      exact (sum_lt_mul_le_half_sq q c).trans_eq (by rw [show (∑ j ∈ Finset.range q, c j) =
        load plan v d q from lineLoadStep_sum plan q v d])

/-- An upper bound on the round-start long neighborhood along a history
implies the long exposure budget used by the G4 first-failure reduction. -/
theorem certified_long_exposure_le_of_neighborhood
    (hBounds : CertificateConcretePrefixAlpha.SourceWavefrontBounds)
    {n q : ℕ} (hn : 1 ≤ n) (hcut : cutoff0 ≤ aStar0 n)
    {s r : Fin (orderedPieces fullLeaves).length} (hsr : s ≤ r)
    (hq : q ≤ pieceEndRound n s) {v : Point} (hv : v ∈ RawNibbleTarget.grid n)
    (hvr : ((v.1 : ℝ) / n, (v.2 : ℝ) / n) ∈
      NibbleRectanglePlan.region (rectangle ((orderedPieces fullLeaves).get r)))
    (states : ℕ → State) {err : ℝ}
    (hbudget : (∑ j ∈ Finset.range q, (certifiedPlan cutoff0 eta0 n).increment j) * err ≤
      eta0 / 100 * Real.log (n : ℝ))
    (hD : ∀ j < q, longNeighborhoodBound (certifiedPlan cutoff0 eta0 n) j (states j) (aStar0 n) v err) :
    let sc := certifiedSchedule cutoff0 eta0 n
    (∑ j ∈ Finset.range q,
      ∑ w ∈ longLongBlockers sc j (states j) (aStar0 n) v, sampling sc j (states j) w) ≤
      longExposureBound n := by
  have hsq := certifiedPlan_long_square_load_le hBounds hn (aStar0_le_side hn) hsr hq hv hvr
  exact (long_exposure_le_square_load (certifiedPlan cutoff0 eta0 n) q (aStar0 n) v states err hcut hD).trans
    (add_le_add hsq hbudget)

end NibbleCertifiedLongExposure

import NibbleDirectionIndependence
import NibbleReachableExpectation
import SubPoissonMomentClosures
import NibblePhiBounds
import GammaMinusOneTail

/-! Stopped exponential supermartingale for independent line-hit triggers
(Proposition 4.2 Step 4: `N_med` and `D_{\le a_*}`). Uses `NibbleDirectionIndependence`
to factor products across pairwise disjoint off-center line traces. -/

open GridLineSupports RawNibbleProcess RawNibbleLaw NibbleDirectionIndependence
open SubPoissonMomentClosures NibbleClockWeights NibbleReachableExpectation
open scoped BigOperators Classical

namespace NibbleMedSupermartingale

section StoppedExpSupermartingale

noncomputable def hitInd (L : Finset Point) (s : State) : ℝ :=
  if (L ∩ s.raw).Nonempty then 1 else 0

private theorem hitInd_initial (L : Finset Point) : hitInd L initial = 0 := by
  simp [hitInd, initial]

private theorem hitInd_mono (L : Finset Point) (sc : Schedule) (r : ℕ) (s : State)
    (bits : sc.grid → Bool) (h : (L ∩ s.raw).Nonempty) :
    hitInd L (transition sc r s bits) = 1 := by
  rw [hitInd, ite_eq_left]
  rcases h with ⟨x, hx⟩
  refine ⟨x, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, ?_⟩⟩
  exact Finset.mem_union_left _ (Finset.mem_inter.mp hx).2

private theorem hitInd_step_of_zero (L : Finset Point) (sc : Schedule) (r : ℕ) (s : State)
    (bits : sc.grid → Bool) (h : ¬ (L ∩ s.raw).Nonempty) :
    hitInd L (transition sc r s bits) =
      if (L ∩ drawn sc r s (liftBits sc.grid bits)).Nonempty then 1 else 0 := by
  have heq : (L ∩ (transition sc r s bits).raw).Nonempty ↔
      (L ∩ drawn sc r s (liftBits sc.grid bits)).Nonempty := by
    constructor
    · rintro ⟨x, hx⟩
      rcases Finset.mem_inter.mp hx with ⟨hxL, hxRaw⟩
      rcases Finset.mem_union.mp hxRaw with hxOld | hxNew
      · exact (h ⟨x, Finset.mem_inter.mpr ⟨hxL, hxOld⟩⟩).elim
      · exact ⟨x, Finset.mem_inter.mpr ⟨hxL, hxNew⟩⟩
    · rintro ⟨x, hx⟩
      rcases Finset.mem_inter.mp hx with ⟨hxL, hxNew⟩
      exact ⟨x, Finset.mem_inter.mpr ⟨hxL, Finset.mem_union_right _ hxNew⟩⟩
  unfold hitInd
  simp [heq]

private noncomputable def lineCoordSupport (sc : Schedule) (L : Finset Point) : Finset sc.grid :=
  sc.grid.attach.filter fun w => w.val ∈ L

private theorem lineCoordSupport_pairwiseDisjoint {J : Type*} [DecidableEq J]
    (sc : Schedule) (lines : Finset J) (L : J → Finset Point)
    (hdisj : (↑lines : Set J).PairwiseDisjoint L) :
    (↑lines : Set J).PairwiseDisjoint (fun j => lineCoordSupport sc (L j)) := by
  intro i hi j hj hij
  apply Finset.disjoint_left.mpr
  intro w hwi hwj
  have h1 : w.val ∈ L i := (Finset.mem_filter.mp hwi).2
  have h2 : w.val ∈ L j := (Finset.mem_filter.mp hwj).2
  exact Finset.disjoint_left.mp (hdisj hi hj hij) h1 h2

private theorem stepFactor_local (sc : Schedule) (r : ℕ) (s : State)
    (L : Finset Point) (α : ℝ) :
    IsLocal (lineCoordSupport sc L)
      (fun bits : sc.grid → Bool =>
        Real.exp (α * (hitInd L (transition sc r s bits) - hitInd L s))) := by
  intro x y hxy
  dsimp only
  by_cases hOld : (L ∩ s.raw).Nonempty
  · rw [hitInd_mono L sc r s x hOld, hitInd_mono L sc r s y hOld]
  · rw [hitInd_step_of_zero L sc r s x hOld, hitInd_step_of_zero L sc r s y hOld]
    have hiff : (L ∩ drawn sc r s (liftBits sc.grid x)).Nonempty ↔
        (L ∩ drawn sc r s (liftBits sc.grid y)).Nonempty := by
      constructor <;> rintro ⟨w, hw⟩ <;>
        rcases Finset.mem_inter.mp hw with ⟨hwL, hwD⟩ <;>
        rcases Finset.mem_filter.mp hwD with ⟨hwC, hwBit⟩ <;>
        have hwG : w ∈ sc.grid := ((mem_candidates_iff sc r s w).mp hwC).1 <;>
        have hsup : (⟨w, hwG⟩ : sc.grid) ∈ lineCoordSupport sc L :=
          Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hwL⟩ <;>
        have heqBit := hxy ⟨w, hwG⟩ hsup <;>
        refine ⟨w, Finset.mem_inter.mpr ⟨hwL, Finset.mem_filter.mpr ⟨hwC, ?_⟩⟩⟩
      · rw [liftBits_at sc.grid y ⟨w, hwG⟩, ← heqBit]
        exact (liftBits_at sc.grid x ⟨w, hwG⟩).symm.trans hwBit
      · rw [liftBits_at sc.grid x ⟨w, hwG⟩, heqBit]
        exact (liftBits_at sc.grid y ⟨w, hwG⟩).symm.trans hwBit
    simp [hiff]

private theorem one_round_hitExp_le {J : Type*} [DecidableEq J]
    (sc : Schedule) (r : ℕ) (s : State) (lines : Finset J) (L : J → Finset Point)
    (α : J → ℝ) (pCap : J → ℝ)
    (hinc : 0 ≤ sc.increment r) (hshort : ∀ v, 0 ≤ sc.shortSurvival r v)
    (hlong : ∀ v, 0 ≤ s.longSurvival v)
    (hα : ∀ j ∈ lines, 0 ≤ α j) (hpCap : ∀ j ∈ lines, 0 ≤ pCap j)
    (hdisj : (↑lines : Set J).PairwiseDisjoint L)
    (hhit : ∀ j ∈ lines, ¬ (L j ∩ s.raw).Nonempty →
      (∑ bits : sc.grid → Bool, roundLaw sc r s bits *
        (if ((L j) ∩ drawn sc r s (liftBits sc.grid bits)).Nonempty then (1 : ℝ) else 0)) ≤
        pCap j) :
    (∑ bits : sc.grid → Bool, roundLaw sc r s bits *
        Real.exp (∑ j ∈ lines, α j * (hitInd (L j) (transition sc r s bits) - hitInd (L j) s))) ≤
      Real.exp (∑ j ∈ lines, (Real.exp (α j) - 1) * pCap j) := by
  have hlaw_nn : ∀ bits, 0 ≤ roundLaw sc r s bits :=
    fun bits => roundLaw_nonneg sc r s bits hinc hshort hlong
  have hprod_eq : ∀ bits : sc.grid → Bool,
      Real.exp (∑ j ∈ lines, α j * (hitInd (L j) (transition sc r s bits) - hitInd (L j) s)) =
        ∏ j ∈ lines, Real.exp (α j * (hitInd (L j) (transition sc r s bits) - hitInd (L j) s)) := by
    intro bits
    exact Real.exp_sum lines _
  simp_rw [hprod_eq]
  unfold roundLaw
  rw [law_expect_prod_of_pairwiseDisjoint _ lines (fun j => lineCoordSupport sc (L j))
    (fun j bits => Real.exp (α j * (hitInd (L j) (transition sc r s bits) - hitInd (L j) s)))
    (lineCoordSupport_pairwiseDisjoint sc lines L hdisj)
    (fun j _ => stepFactor_local sc r s (L j) (α j))]
  rw [Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro j _
    exact Finset.sum_nonneg fun bits _ => mul_nonneg (hlaw_nn bits) (Real.exp_nonneg _)
  · intro j hj
    have hexp_nn : 0 ≤ (Real.exp (α j) - 1) * pCap j :=
      mul_nonneg (sub_nonneg.mpr (Real.one_le_exp (hα j hj))) (hpCap j hj)
    by_cases hOld : (L j ∩ s.raw).Nonempty
    · have h1 : ∀ bits : sc.grid → Bool,
          Real.exp (α j * (hitInd (L j) (transition sc r s bits) - hitInd (L j) s)) = 1 := by
        intro bits
        rw [hitInd_mono (L j) sc r s bits hOld]
        have : hitInd (L j) s = 1 := ite_eq_left hOld
        rw [this, sub_self, mul_zero, Real.exp_zero]
      simp_rw [h1, mul_one]
      have hsum1 : (∑ bits : sc.grid → Bool,
          PrefixBernoulli.law (fun w : sc.grid => sampling sc r s w.val) bits) = 1 :=
        roundLaw_sum sc r s
      rw [hsum1]
      exact Real.one_le_exp hexp_nn
    · have hzero : hitInd (L j) s = 0 := ite_eq_right hOld
      have hrewrite : ∀ bits : sc.grid → Bool,
          Real.exp (α j * (hitInd (L j) (transition sc r s bits) - hitInd (L j) s)) =
            1 + (Real.exp (α j) - 1) *
              (if ((L j) ∩ drawn sc r s (liftBits sc.grid bits)).Nonempty then (1 : ℝ) else 0) := by
        intro bits
        rw [hitInd_step_of_zero (L j) sc r s bits hOld, hzero, sub_zero]
        split_ifs
        · simp
        · simp
      simp_rw [hrewrite, mul_add, mul_one, Finset.sum_add_distrib]
      have hsum1 : (∑ bits : sc.grid → Bool,
          PrefixBernoulli.law (fun w : sc.grid => sampling sc r s w.val) bits) = 1 :=
        roundLaw_sum sc r s
      rw [hsum1]
      have hmul_comm :
          (∑ bits : sc.grid → Bool,
            PrefixBernoulli.law (fun w : sc.grid => sampling sc r s w.val) bits *
              ((Real.exp (α j) - 1) *
                if ((L j) ∩ drawn sc r s (liftBits sc.grid bits)).Nonempty then (1 : ℝ) else 0)) =
          (Real.exp (α j) - 1) * ∑ bits : sc.grid → Bool, roundLaw sc r s bits *
            (if ((L j) ∩ drawn sc r s (liftBits sc.grid bits)).Nonempty then (1 : ℝ) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun bits _ => by unfold roundLaw; ring
      rw [hmul_comm]
      have hstep_le :
          1 + (Real.exp (α j) - 1) * ∑ bits : sc.grid → Bool, roundLaw sc r s bits *
            (if ((L j) ∩ drawn sc r s (liftBits sc.grid bits)).Nonempty then (1 : ℝ) else 0) ≤
          1 + (Real.exp (α j) - 1) * pCap j := by
        refine add_le_add le_rfl ?_
        exact mul_le_mul_of_nonneg_left (hhit j hj hOld) (sub_nonneg.mpr (Real.one_le_exp (hα j hj)))
      exact hstep_le.trans (by linarith [Real.add_one_le_exp ((Real.exp (α j) - 1) * pCap j)])

/-- Stopped exponential supermartingale bound for pairwise disjoint first-hit line triggers. -/
theorem stopped_hitExp_expectation_le {J : Type*} [DecidableEq J]
    (sc : Schedule) (q : ℕ) (active : ℕ → State → Prop)
    (lines : Finset J) (L : J → Finset Point) (α : J → ℝ) (pCap : ℕ → J → ℝ)
    (hinc : ∀ r, 0 ≤ sc.increment r) (hshort : ∀ r v, 0 ≤ sc.shortSurvival r v)
    (hα : ∀ j ∈ lines, 0 ≤ α j) (hpCap : ∀ r j, j ∈ lines → 0 ≤ pCap r j)
    (hdisj : (↑lines : Set J).PairwiseDisjoint L)
    (hactive_mono : ∀ r s bits, active (r + 1) (transition sc r s bits) → active r s)
    (hhit : ∀ r < q, ∀ s, Reachable sc r 0 initial s → active r s →
      ∀ j ∈ lines, ¬ (L j ∩ s.raw).Nonempty →
        (∑ bits : sc.grid → Bool, roundLaw sc r s bits *
          (if ((L j) ∩ drawn sc r s (liftBits sc.grid bits)).Nonempty then (1 : ℝ) else 0)) ≤
          pCap r j) :
    expectationFrom sc (fun out =>
        if active q out then Real.exp (∑ j ∈ lines, α j * hitInd (L j) out) else 0) q 0 initial ≤
      Real.exp (∑ r ∈ Finset.range q, ∑ j ∈ lines, (Real.exp (α j) - 1) * pCap r j) := by
  have hprefix : ∀ r ≤ q,
      expectationFrom sc (fun s =>
          if active r s then Real.exp (∑ j ∈ lines, α j * hitInd (L j) s) else 0) r 0 initial ≤
        Real.exp (∑ i ∈ Finset.range r, ∑ j ∈ lines, (Real.exp (α j) - 1) * pCap i j) := by
    intro r
    induction r with
    | zero =>
      intro _
      simp only [expectationFrom, Finset.range_zero, Finset.sum_empty, Real.exp_zero]
      split_ifs
      · simp [hitInd_initial]
      · exact zero_le_one
    | succ r ih =>
      intro hrq
      have ihr := ih (Nat.le_of_lt hrq)
      have hsplit :
          expectationFrom sc (fun s =>
              if active (r + 1) s then Real.exp (∑ j ∈ lines, α j * hitInd (L j) s) else 0)
            (r + 1) 0 initial =
          expectationFrom sc (fun s =>
              ∑ bits : sc.grid → Bool, roundLaw sc r s bits *
                (if active (r + 1) (transition sc r s bits) then
                  Real.exp (∑ j ∈ lines, α j * hitInd (L j) (transition sc r s bits)) else 0))
            r 0 initial := by
        have hcomp : ∀ k t s,
            expectationFrom sc (fun u =>
                if active (t + k + 1) u then Real.exp (∑ j ∈ lines, α j * hitInd (L j) u) else 0)
              (k + 1) t s =
            expectationFrom sc (fun u =>
                ∑ bits : sc.grid → Bool, roundLaw sc (t + k) u bits *
                  (if active (t + k + 1) (transition sc (t + k) u bits) then
                    Real.exp (∑ j ∈ lines, α j * hitInd (L j) (transition sc (t + k) u bits))
                  else 0))
              k t s := by
          intro k
          induction k with
          | zero => intro t s; simp [expectationFrom]
          | succ k ihk =>
            intro t s
            change ∑ bits : sc.grid → Bool, roundLaw sc t s bits *
                expectationFrom sc (fun u =>
                  if active (t + (k + 1) + 1) u then Real.exp (∑ j ∈ lines, α j * hitInd (L j) u) else 0)
                (k + 1) (t + 1) (transition sc t s bits) =
              ∑ bits : sc.grid → Bool, roundLaw sc t s bits *
                expectationFrom sc (fun u =>
                  ∑ b : sc.grid → Bool, roundLaw sc (t + (k + 1)) u b *
                    (if active (t + (k + 1) + 1) (transition sc (t + (k + 1)) u b) then
                      Real.exp (∑ j ∈ lines, α j * hitInd (L j) (transition sc (t + (k + 1)) u b))
                    else 0))
                k (t + 1) (transition sc t s bits)
            refine Finset.sum_congr rfl fun bits _ => ?_
            congr 1
            have h1 : t + (k + 1) + 1 = (t + 1) + k + 1 := by omega
            have h2 : t + (k + 1) = (t + 1) + k := by omega
            simp_rw [h1, h2]
            exact ihk (t + 1) (transition sc t s bits)
        simpa using hcomp r 0 initial
      rw [hsplit]
      let stepExp : ℝ := Real.exp (∑ j ∈ lines, (Real.exp (α j) - 1) * pCap r j)
      have hstep_expect :
          expectationFrom sc (fun s =>
              ∑ bits : sc.grid → Bool, roundLaw sc r s bits *
                (if active (r + 1) (transition sc r s bits) then
                  Real.exp (∑ j ∈ lines, α j * hitInd (L j) (transition sc r s bits)) else 0))
            r 0 initial ≤
          expectationFrom sc (fun s =>
              stepExp * (if active r s then Real.exp (∑ j ∈ lines, α j * hitInd (L j) s) else 0))
            r 0 initial := by
        refine expectationFrom_le_of_reachable sc _ _ r 0 initial (fun i _ _ => hinc i)
          (fun i _ _ => hshort i) (fun _ => zero_le_one) ?_
        intro s hreach
        have hlong_s := reachable_longSurvival_nonneg sc r 0 initial s hreach (fun _ => zero_le_one)
        by_cases hact : active r s
        · rw [ite_eq_left hact]
          calc
            (∑ bits : sc.grid → Bool, roundLaw sc r s bits *
                (if active (r + 1) (transition sc r s bits) then
                  Real.exp (∑ j ∈ lines, α j * hitInd (L j) (transition sc r s bits)) else 0))
                ≤ ∑ bits : sc.grid → Bool, roundLaw sc r s bits *
                    Real.exp (∑ j ∈ lines, α j * hitInd (L j) (transition sc r s bits)) := by
                  refine Finset.sum_le_sum fun bits _ => ?_
                  refine mul_le_mul_of_nonneg_left ?_ (roundLaw_nonneg sc r s bits (hinc r) (hshort r) hlong_s)
                  split_ifs
                  · exact le_rfl
                  · exact Real.exp_nonneg _
            _ = Real.exp (∑ j ∈ lines, α j * hitInd (L j) s) *
                  ∑ bits : sc.grid → Bool, roundLaw sc r s bits *
                    Real.exp (∑ j ∈ lines, α j * (hitInd (L j) (transition sc r s bits) - hitInd (L j) s)) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun bits _ => ?_
                  have heq_sum :
                      (∑ j ∈ lines, α j * hitInd (L j) s) +
                        ∑ j ∈ lines, α j * (hitInd (L j) (transition sc r s bits) - hitInd (L j) s) =
                      ∑ j ∈ lines, α j * hitInd (L j) (transition sc r s bits) := by
                    rw [← Finset.sum_add_distrib]
                    refine Finset.sum_congr rfl fun j _ => by ring
                  calc
                    roundLaw sc r s bits * Real.exp (∑ j ∈ lines, α j * hitInd (L j) (transition sc r s bits))
                        = roundLaw sc r s bits *
                            (Real.exp (∑ j ∈ lines, α j * hitInd (L j) s) *
                              Real.exp (∑ j ∈ lines, α j * (hitInd (L j) (transition sc r s bits) - hitInd (L j) s))) := by
                            rw [← Real.exp_add, heq_sum]
                    _ = Real.exp (∑ j ∈ lines, α j * hitInd (L j) s) *
                          (roundLaw sc r s bits *
                            Real.exp (∑ j ∈ lines, α j * (hitInd (L j) (transition sc r s bits) - hitInd (L j) s))) := by
                          ring
            _ ≤ Real.exp (∑ j ∈ lines, α j * hitInd (L j) s) * stepExp := by
                  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
                  exact one_round_hitExp_le sc r s lines L α (pCap r) (hinc r) (hshort r) hlong_s
                    hα (hpCap r) hdisj (hhit r hrq s hreach hact)
            _ = stepExp * Real.exp (∑ j ∈ lines, α j * hitInd (L j) s) := by ring
        · have hzero : ∀ bits : sc.grid → Bool,
              (if active (r + 1) (transition sc r s bits) then
                Real.exp (∑ j ∈ lines, α j * hitInd (L j) (transition sc r s bits)) else 0) = 0 := by
            intro bits
            exact ite_eq_right fun h' => hact (hactive_mono r s bits h')
          simp [hact, hzero]
      refine hstep_expect.trans ?_
      rw [expectationFrom_const_mul]
      calc
        stepExp * expectationFrom sc (fun s =>
            if active r s then Real.exp (∑ j ∈ lines, α j * hitInd (L j) s) else 0) r 0 initial
            ≤ stepExp * Real.exp (∑ i ∈ Finset.range r, ∑ j ∈ lines, (Real.exp (α j) - 1) * pCap i j) :=
              mul_le_mul_of_nonneg_left ihr (Real.exp_nonneg _)
        _ = Real.exp (∑ i ∈ Finset.range (r + 1), ∑ j ∈ lines, (Real.exp (α j) - 1) * pCap i j) := by
              rw [Finset.sum_range_succ, add_comm, Real.exp_add]
  exact hprefix q le_rfl

/-- Markov tail bound for any weighted count of hit lines (used for `N_med` and `D_{\le a_*}`). -/
theorem stopped_hitSum_tail_le {J : Type*} [DecidableEq J]
    (sc : Schedule) (q : ℕ) (active : ℕ → State → Prop)
    (lines : Finset J) (L : J → Finset Point) (α : J → ℝ) (pCap : ℕ → J → ℝ)
    (threshold : ℝ)
    (hinc : ∀ r, 0 ≤ sc.increment r) (hshort : ∀ r v, 0 ≤ sc.shortSurvival r v)
    (hα : ∀ j ∈ lines, 0 ≤ α j) (hpCap : ∀ r j, j ∈ lines → 0 ≤ pCap r j)
    (hdisj : (↑lines : Set J).PairwiseDisjoint L)
    (hactive_mono : ∀ r s bits, active (r + 1) (transition sc r s bits) → active r s)
    (hhit : ∀ r < q, ∀ s, Reachable sc r 0 initial s → active r s →
      ∀ j ∈ lines, ¬ (L j ∩ s.raw).Nonempty →
        (∑ bits : sc.grid → Bool, roundLaw sc r s bits *
          (if ((L j) ∩ drawn sc r s (liftBits sc.grid bits)).Nonempty then (1 : ℝ) else 0)) ≤
          pCap r j) :
    expectationFrom sc (fun out =>
        if active q out ∧ threshold ≤ ∑ j ∈ lines, α j * hitInd (L j) out
        then (1 : ℝ) else 0) q 0 initial ≤
      Real.exp (-threshold + ∑ r ∈ Finset.range q, ∑ j ∈ lines, (Real.exp (α j) - 1) * pCap r j) := by
  have hexp := stopped_hitExp_expectation_le sc q active lines L α pCap hinc hshort hα hpCap hdisj
    hactive_mono hhit
  have hpoint : ∀ out : State,
      (if active q out ∧ threshold ≤ ∑ j ∈ lines, α j * hitInd (L j) out then (1 : ℝ) else 0) ≤
        Real.exp (-threshold) *
          (if active q out then Real.exp (∑ j ∈ lines, α j * hitInd (L j) out) else 0) := by
    intro out
    by_cases hact : active q out
    · by_cases hth : threshold ≤ ∑ j ∈ lines, α j * hitInd (L j) out
      · rw [ite_eq_left ⟨hact, hth⟩, ite_eq_left hact, ← Real.exp_add]
        exact Real.one_le_exp (by linarith)
      · rw [ite_eq_right (fun h => hth h.2), ite_eq_left hact]
        exact mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
    · simp [hact]
  have hle := expectationFrom_le_of_le sc _ _ q 0 initial (fun i _ _ => hinc i)
    (fun i _ _ => hshort i) (fun _ => zero_le_one) hpoint
  rw [expectationFrom_const_mul] at hle
  refine hle.trans ?_
  calc
    Real.exp (-threshold) *
        expectationFrom sc (fun out =>
          if active q out then Real.exp (∑ j ∈ lines, α j * hitInd (L j) out) else 0) q 0 initial
        ≤ Real.exp (-threshold) *
            Real.exp (∑ r ∈ Finset.range q, ∑ j ∈ lines, (Real.exp (α j) - 1) * pCap r j) :=
          mul_le_mul_of_nonneg_left hexp (Real.exp_nonneg _)
    _ = _ := (Real.exp_add _ _).symm

end StoppedExpSupermartingale

section Prop42Step4MedClosures

/-- Proposition 4.2 Step 4a (`N_med`): tail bound on the number of medium/short lines
`a(L) ≤ aStar` through `v` that have already been hit outside `v` by round `q`. -/
theorem nMed_tail_le (sc : Schedule) (q aStar : ℕ) (v : Point)
    (active : ℕ → State → Prop) (pCap : ℕ → Point → ℝ) (threshold : ℝ)
    (hinc : ∀ r, 0 ≤ sc.increment r) (hshort : ∀ r v', 0 ≤ sc.shortSurvival r v')
    (hpCap : ∀ r d, d ∈ shortDirections aStar → 0 ≤ pCap r d)
    (hactive_mono : ∀ r s bits, active (r + 1) (transition sc r s bits) → active r s)
    (hhit : ∀ r < q, ∀ s, Reachable sc r 0 initial s → active r s →
      ∀ d ∈ shortDirections aStar, ¬ (NibbleDirectionSupports.lineSupport sc.grid v d ∩ s.raw).Nonempty →
        (∑ bits : sc.grid → Bool, roundLaw sc r s bits *
          (if (NibbleDirectionSupports.lineSupport sc.grid v d ∩ drawn sc r s (liftBits sc.grid bits)).Nonempty
            then (1 : ℝ) else 0)) ≤ pCap r d) :
    expectationFrom sc (fun out =>
        if active q out ∧
            threshold ≤ ((shortDirections aStar).filter (fun d =>
              (NibbleDirectionSupports.lineSupport sc.grid v d ∩ out.raw).Nonempty)).card
        then (1 : ℝ) else 0) q 0 initial ≤
      Real.exp (-threshold + (Real.exp 1 - 1) *
        ∑ r ∈ Finset.range q, ∑ d ∈ shortDirections aStar, pCap r d) := by
  have htail := stopped_hitSum_tail_le sc q active (shortDirections aStar)
    (NibbleDirectionSupports.lineSupport sc.grid v) (fun _ => 1) pCap threshold
    hinc hshort (fun _ _ => zero_le_one) hpCap
    (NibbleDirectionSupports.lineSupport_pairwiseDisjoint aStar sc.grid v)
    hactive_mono hhit
  have hcard_eq : ∀ out : State,
      (∑ d ∈ shortDirections aStar,
          (1 : ℝ) * hitInd (NibbleDirectionSupports.lineSupport sc.grid v d) out) =
        (((shortDirections aStar).filter (fun d =>
          (NibbleDirectionSupports.lineSupport sc.grid v d ∩ out.raw).Nonempty)).card : ℝ) := by
    intro out
    simp only [one_mul, hitInd, Finset.sum_boole]
  have hrhs_eq :
      (∑ r ∈ Finset.range q, ∑ d ∈ shortDirections aStar, (Real.exp 1 - 1) * pCap r d) =
        (Real.exp 1 - 1) * ∑ r ∈ Finset.range q, ∑ d ∈ shortDirections aStar, pCap r d := by
    simp_rw [← Finset.mul_sum]
  simp_rw [hcard_eq] at htail
  rwa [hrhs_eq] at htail

/-- Proposition 4.2 Step 4b (`D_{\le a_*}` medium range `A0 < a(L) ≤ aStar`):
exponential supermartingale tail with line weight `20 / directionSize d` (for `20 ≤ A0`,
so `exp (20 / a) - 1 ≤ 40 / a`). -/
theorem dMed_tail_le (sc : Schedule) (q A0 aStar : ℕ) (v : Point)
    (active : ℕ → State → Prop) (pCap : ℕ → Point → ℝ) (threshold : ℝ)
    (hA0 : 20 ≤ A0)
    (hinc : ∀ r, 0 ≤ sc.increment r) (hshort : ∀ r v', 0 ≤ sc.shortSurvival r v')
    (hpCap : ∀ r d, d ∈ (shortDirections aStar).filter (fun d => A0 < directionSize d) → 0 ≤ pCap r d)
    (hactive_mono : ∀ r s bits, active (r + 1) (transition sc r s bits) → active r s)
    (hhit : ∀ r < q, ∀ s, Reachable sc r 0 initial s → active r s →
      ∀ d ∈ (shortDirections aStar).filter (fun d => A0 < directionSize d),
        ¬ (NibbleDirectionSupports.lineSupport sc.grid v d ∩ s.raw).Nonempty →
          (∑ bits : sc.grid → Bool, roundLaw sc r s bits *
            (if (NibbleDirectionSupports.lineSupport sc.grid v d ∩ drawn sc r s (liftBits sc.grid bits)).Nonempty
              then (1 : ℝ) else 0)) ≤ pCap r d) :
    let medDirs := (shortDirections aStar).filter (fun d => A0 < directionSize d)
    expectationFrom sc (fun out =>
        if active q out ∧
            threshold ≤ ∑ d ∈ medDirs, (1 / (directionSize d : ℝ)) *
              hitInd (NibbleDirectionSupports.lineSupport sc.grid v d) out
        then (1 : ℝ) else 0) q 0 initial ≤
      Real.exp (-(20 * threshold) +
        ∑ r ∈ Finset.range q, ∑ d ∈ medDirs, (40 / (directionSize d : ℝ)) * pCap r d) := by
  intro medDirs
  have htail := stopped_hitSum_tail_le sc q active medDirs
    (NibbleDirectionSupports.lineSupport sc.grid v)
    (fun d => 20 / (directionSize d : ℝ)) pCap (20 * threshold)
    hinc hshort
    (fun d _ => by positivity)
    hpCap
    ((NibbleDirectionSupports.lineSupport_pairwiseDisjoint aStar sc.grid v).subset
      (Finset.filter_subset _ _))
    hactive_mono hhit
  have hsum_eq : ∀ out : State,
      (∑ d ∈ medDirs, (20 / (directionSize d : ℝ)) *
          hitInd (NibbleDirectionSupports.lineSupport sc.grid v d) out) =
        20 * ∑ d ∈ medDirs, (1 / (directionSize d : ℝ)) *
          hitInd (NibbleDirectionSupports.lineSupport sc.grid v d) out := by
    intro out
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => by ring
  have hth_iff : ∀ out : State,
      20 * threshold ≤ 20 * ∑ d ∈ medDirs, (1 / (directionSize d : ℝ)) *
          hitInd (NibbleDirectionSupports.lineSupport sc.grid v d) out ↔
        threshold ≤ ∑ d ∈ medDirs, (1 / (directionSize d : ℝ)) *
          hitInd (NibbleDirectionSupports.lineSupport sc.grid v d) out := by
    intro out
    exact mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 20)
  have hexp_bound :
      (∑ r ∈ Finset.range q, ∑ d ∈ medDirs,
          (Real.exp (20 / (directionSize d : ℝ)) - 1) * pCap r d) ≤
        ∑ r ∈ Finset.range q, ∑ d ∈ medDirs, (40 / (directionSize d : ℝ)) * pCap r d := by
    refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun d hd => ?_
    have hd_gt : A0 < directionSize d := (Finset.mem_filter.mp hd).2
    have ha_ge : (20 : ℝ) ≤ (directionSize d : ℝ) := by exact_mod_cast (le_trans hA0 hd_gt.le)
    have ha_pos : (0 : ℝ) < directionSize d := by linarith
    have ht0 : 0 ≤ 20 / (directionSize d : ℝ) := by positivity
    have ht1 : 20 / (directionSize d : ℝ) ≤ 1 := (div_le_one ha_pos).mpr ha_ge
    have hmul := GammaMinusOneTail.exp_mul_sub_one_le (a := 1) zero_le_one ht0 ht1
    rw [mul_one] at hmul
    have hexp1 : Real.exp 1 - 1 ≤ 2 := by
      have : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      linarith
    have hfactor : Real.exp (20 / (directionSize d : ℝ)) - 1 ≤ 40 / (directionSize d : ℝ) := by
      calc
        Real.exp (20 / (directionSize d : ℝ)) - 1
            ≤ (20 / (directionSize d : ℝ)) * (Real.exp 1 - 1) := hmul
        _ ≤ (20 / (directionSize d : ℝ)) * 2 := mul_le_mul_of_nonneg_left hexp1 ht0
        _ = 40 / (directionSize d : ℝ) := by ring
    exact mul_le_mul_of_nonneg_right hfactor (hpCap r d hd)
  have hle_exp :
      Real.exp (-(20 * threshold) +
          ∑ r ∈ Finset.range q, ∑ d ∈ medDirs,
            (Real.exp (20 / (directionSize d : ℝ)) - 1) * pCap r d) ≤
        Real.exp (-(20 * threshold) +
          ∑ r ∈ Finset.range q, ∑ d ∈ medDirs, (40 / (directionSize d : ℝ)) * pCap r d) :=
    Real.exp_le_exp.mpr (add_le_add le_rfl hexp_bound)
  simp_rw [hsum_eq, hth_iff] at htail
  exact htail.trans hle_exp

end Prop42Step4MedClosures

section Prop44Step3SMed

/-- First-hit round index (`0`-based) for a line trace `L`, recovered directly from `s.arrival`. -/
noncomputable def firstHitRound (L : Finset Point) (s : State) : ℕ :=
  if h : (L ∩ s.raw).Nonempty then
    (L ∩ s.raw).inf' h s.arrival - 1
  else 0

noncomputable def hitTimeWeight (L : Finset Point) (w : ℕ → ℝ) (s : State) : ℝ :=
  if (L ∩ s.raw).Nonempty then w (firstHitRound L s) else 0

private theorem hitTimeWeight_initial (L : Finset Point) (w : ℕ → ℝ) :
    hitTimeWeight L w initial = 0 := by
  simp [hitTimeWeight, initial]

private theorem hitTimeWeight_step_of_hit (L : Finset Point) (w : ℕ → ℝ)
    (sc : Schedule) (r : ℕ) (s : State) (bits : sc.grid → Bool)
    (harr : ∀ x ∈ s.raw, 1 ≤ s.arrival x ∧ s.arrival x ≤ r)
    (h : (L ∩ s.raw).Nonempty) :
    hitTimeWeight L w (transition sc r s bits) = hitTimeWeight L w s := by
  let next := transition sc r s bits
  have hnext : (L ∩ next.raw).Nonempty := by
    rcases h with ⟨x, hx⟩
    exact ⟨x, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,
      Finset.mem_union_left _ (Finset.mem_inter.mp hx).2⟩⟩
  have hinf : (L ∩ next.raw).inf' hnext next.arrival = (L ∩ s.raw).inf' h s.arrival := by
    apply le_antisymm
    · refine le_trans ?_ le_rfl
      rcases Finset.exists_mem_eq_inf' h s.arrival with ⟨x, hx, hxinf⟩
      have hxRaw := (Finset.mem_inter.mp hx).2
      have hxNext : x ∈ L ∩ next.raw :=
        Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, Finset.mem_union_left _ hxRaw⟩
      rw [hxinf]
      have harr_eq : next.arrival x = s.arrival x :=
        advance_arrival_of_raw sc r s (liftBits sc.grid bits) hxRaw
      rw [← harr_eq]
      exact Finset.inf'_le next.arrival hxNext
    · refine Finset.le_inf' hnext _ ?_
      intro y hy
      rcases Finset.mem_inter.mp hy with ⟨hyL, hyRaw⟩
      rcases Finset.mem_union.mp hyRaw with hyOld | hyNew
      · rw [show next.arrival y = s.arrival y from
          advance_arrival_of_raw sc r s (liftBits sc.grid bits) hyOld]
        exact Finset.inf'_le s.arrival (Finset.mem_inter.mpr ⟨hyL, hyOld⟩)
      · rw [show next.arrival y = r + 1 from
          advance_arrival_of_drawn sc r s (liftBits sc.grid bits) hyNew]
        rcases h with ⟨x0, hx0⟩
        have hx0_le : s.arrival x0 ≤ r := (harr x0 (Finset.mem_inter.mp hx0).2).2
        exact le_trans (Finset.inf'_le s.arrival hx0) (hx0_le.trans (Nat.le_succ r))
  change hitTimeWeight L w next = hitTimeWeight L w s
  simp only [hitTimeWeight, ite_eq_left hnext, ite_eq_left h, firstHitRound,
    dite_eq_left hnext, dite_eq_left h, hinf]

private theorem hitTimeWeight_step_of_zero (L : Finset Point) (w : ℕ → ℝ)
    (sc : Schedule) (r : ℕ) (s : State) (bits : sc.grid → Bool)
    (h : ¬ (L ∩ s.raw).Nonempty) :
    hitTimeWeight L w (transition sc r s bits) =
      if (L ∩ drawn sc r s (liftBits sc.grid bits)).Nonempty then w r else 0 := by
  let next := transition sc r s bits
  have hiff : (L ∩ next.raw).Nonempty ↔ (L ∩ drawn sc r s (liftBits sc.grid bits)).Nonempty := by
    constructor
    · rintro ⟨x, hx⟩
      rcases Finset.mem_inter.mp hx with ⟨hxL, hxRaw⟩
      rcases Finset.mem_union.mp hxRaw with hxOld | hxNew
      · exact (h ⟨x, Finset.mem_inter.mpr ⟨hxL, hxOld⟩⟩).elim
      · exact ⟨x, Finset.mem_inter.mpr ⟨hxL, hxNew⟩⟩
    · rintro ⟨x, hx⟩
      rcases Finset.mem_inter.mp hx with ⟨hxL, hxNew⟩
      exact ⟨x, Finset.mem_inter.mpr ⟨hxL, Finset.mem_union_right _ hxNew⟩⟩
  by_cases hd : (L ∩ drawn sc r s (liftBits sc.grid bits)).Nonempty
  · have hnext : (L ∩ next.raw).Nonempty := hiff.mpr hd
    have hinf : (L ∩ next.raw).inf' hnext next.arrival = r + 1 := by
      apply le_antisymm
      · rcases hd with ⟨x, hx⟩
        have hxNew := (Finset.mem_inter.mp hx).2
        have hxNext : x ∈ L ∩ next.raw :=
          Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, Finset.mem_union_right _ hxNew⟩
        have harr : next.arrival x = r + 1 :=
          advance_arrival_of_drawn sc r s (liftBits sc.grid bits) hxNew
        rw [← harr]
        exact Finset.inf'_le next.arrival hxNext
      · refine Finset.le_inf' hnext _ ?_
        intro y hy
        rcases Finset.mem_inter.mp hy with ⟨hyL, hyRaw⟩
        rcases Finset.mem_union.mp hyRaw with hyOld | hyNew
        · exact (h ⟨y, Finset.mem_inter.mpr ⟨hyL, hyOld⟩⟩).elim
        · rw [show next.arrival y = r + 1 from
          advance_arrival_of_drawn sc r s (liftBits sc.grid bits) hyNew]
    change hitTimeWeight L w next = _
    simp only [hitTimeWeight, ite_eq_left hnext, ite_eq_left hd, firstHitRound,
      dite_eq_left hnext, hinf, Nat.add_sub_cancel]
  · have hnext : ¬ (L ∩ next.raw).Nonempty := fun hn => hd (hiff.mp hn)
    change hitTimeWeight L w next = _
    simp only [hitTimeWeight, ite_eq_right hnext, ite_eq_right hd]

/-- Stopped exponential supermartingale for time-varying first-hit weights `w r j`
(Proposition 4.4 Step 3 `S_med(v; q^*)`). -/
theorem stopped_hitTimeExp_expectation_le {J : Type*} [DecidableEq J]
    (sc : Schedule) (q : ℕ) (active : ℕ → State → Prop)
    (lines : Finset J) (L : J → Finset Point) (w : ℕ → J → ℝ) (pCap : ℕ → J → ℝ)
    (θ : ℝ)
    (hinc : ∀ r, 0 ≤ sc.increment r) (hshort : ∀ r v, 0 ≤ sc.shortSurvival r v)
    (hθ : 0 ≤ θ) (hw : ∀ r j, j ∈ lines → 0 ≤ w r j) (hpCap : ∀ r j, j ∈ lines → 0 ≤ pCap r j)
    (hdisj : (↑lines : Set J).PairwiseDisjoint L)
    (hactive_mono : ∀ r s bits, active (r + 1) (transition sc r s bits) → active r s)
    (hhit : ∀ r < q, ∀ s, Reachable sc r 0 initial s → active r s →
      ∀ j ∈ lines, ¬ (L j ∩ s.raw).Nonempty →
        (∑ bits : sc.grid → Bool, roundLaw sc r s bits *
          (if ((L j) ∩ drawn sc r s (liftBits sc.grid bits)).Nonempty then (1 : ℝ) else 0)) ≤
          pCap r j) :
    expectationFrom sc (fun out =>
        if active q out then Real.exp (θ * ∑ j ∈ lines, hitTimeWeight (L j) (fun r => w r j) out)
        else 0) q 0 initial ≤
      Real.exp (∑ r ∈ Finset.range q, ∑ j ∈ lines, (Real.exp (θ * w r j) - 1) * pCap r j) := by
  have hprefix : ∀ r ≤ q,
      expectationFrom sc (fun s =>
          if active r s then Real.exp (θ * ∑ j ∈ lines, hitTimeWeight (L j) (fun i => w i j) s)
          else 0) r 0 initial ≤
        Real.exp (∑ i ∈ Finset.range r, ∑ j ∈ lines, (Real.exp (θ * w i j) - 1) * pCap i j) := by
    intro r
    induction r with
    | zero =>
      intro _
      simp only [expectationFrom, Finset.range_zero, Finset.sum_empty, Real.exp_zero]
      split_ifs
      · simp [hitTimeWeight_initial]
      · exact zero_le_one
    | succ r ih =>
      intro hrq
      have ihr := ih (Nat.le_of_lt hrq)
      have hsplit :
          expectationFrom sc (fun s =>
              if active (r + 1) s then
                Real.exp (θ * ∑ j ∈ lines, hitTimeWeight (L j) (fun i => w i j) s)
              else 0) (r + 1) 0 initial =
          expectationFrom sc (fun s =>
              ∑ bits : sc.grid → Bool, roundLaw sc r s bits *
                (if active (r + 1) (transition sc r s bits) then
                  Real.exp (θ * ∑ j ∈ lines, hitTimeWeight (L j) (fun i => w i j) (transition sc r s bits))
                else 0)) r 0 initial := by
        have hcomp : ∀ k t s,
            expectationFrom sc (fun u =>
                if active (t + k + 1) u then
                  Real.exp (θ * ∑ j ∈ lines, hitTimeWeight (L j) (fun i => w i j) u)
                else 0) (k + 1) t s =
            expectationFrom sc (fun u =>
                ∑ bits : sc.grid → Bool, roundLaw sc (t + k) u bits *
                  (if active (t + k + 1) (transition sc (t + k) u bits) then
                    Real.exp (θ * ∑ j ∈ lines, hitTimeWeight (L j) (fun i => w i j)
                      (transition sc (t + k) u bits))
                  else 0)) k t s := by
          intro k
          induction k with
          | zero => intro t s; simp [expectationFrom]
          | succ k ihk =>
            intro t s
            change ∑ bits : sc.grid → Bool, roundLaw sc t s bits *
                expectationFrom sc (fun u =>
                  if active (t + (k + 1) + 1) u then
                    Real.exp (θ * ∑ j ∈ lines, hitTimeWeight (L j) (fun i => w i j) u)
                  else 0) (k + 1) (t + 1) (transition sc t s bits) =
              ∑ bits : sc.grid → Bool, roundLaw sc t s bits *
                expectationFrom sc (fun u =>
                  ∑ b : sc.grid → Bool, roundLaw sc (t + (k + 1)) u b *
                    (if active (t + (k + 1) + 1) (transition sc (t + (k + 1)) u b) then
                      Real.exp (θ * ∑ j ∈ lines, hitTimeWeight (L j) (fun i => w i j)
                        (transition sc (t + (k + 1)) u b))
                    else 0)) k (t + 1) (transition sc t s bits)
            refine Finset.sum_congr rfl fun bits _ => ?_
            congr 1
            have h1 : t + (k + 1) + 1 = (t + 1) + k + 1 := by omega
            have h2 : t + (k + 1) = (t + 1) + k := by omega
            simp_rw [h1, h2]
            exact ihk (t + 1) (transition sc t s bits)
        simpa using hcomp r 0 initial
      rw [hsplit]
      let stepExp : ℝ := Real.exp (∑ j ∈ lines, (Real.exp (θ * w r j) - 1) * pCap r j)
      have hstep_expect :
          expectationFrom sc (fun s =>
              ∑ bits : sc.grid → Bool, roundLaw sc r s bits *
                (if active (r + 1) (transition sc r s bits) then
                  Real.exp (θ * ∑ j ∈ lines, hitTimeWeight (L j) (fun i => w i j) (transition sc r s bits))
                else 0)) r 0 initial ≤
          expectationFrom sc (fun s =>
              stepExp * (if active r s then
                Real.exp (θ * ∑ j ∈ lines, hitTimeWeight (L j) (fun i => w i j) s) else 0))
            r 0 initial := by
        refine expectationFrom_le_of_reachable sc _ _ r 0 initial (fun i _ _ => hinc i)
          (fun i _ _ => hshort i) (fun _ => zero_le_one) ?_
        intro s hreach
        have hlong_s := reachable_longSurvival_nonneg sc r 0 initial s hreach (fun _ => zero_le_one)
        have harr_s : ∀ x ∈ s.raw, 1 ≤ s.arrival x ∧ s.arrival x ≤ r :=
          fun x hx => by
            simpa using reachable_arrival_bounds sc r 0 initial s hreach
              (fun _ hy => (Finset.notMem_empty _ hy).elim) x hx
        by_cases hact : active r s
        · rw [ite_eq_left hact]
          have hone_round :
              (∑ bits : sc.grid → Bool, roundLaw sc r s bits *
                Real.exp (θ * ∑ j ∈ lines,
                  (hitTimeWeight (L j) (fun i => w i j) (transition sc r s bits) -
                   hitTimeWeight (L j) (fun i => w i j) s))) ≤ stepExp := by
            have hdiff (bits : sc.grid → Bool) (j : J) :
                θ * (hitTimeWeight (L j) (fun i => w i j) (transition sc r s bits) -
                    hitTimeWeight (L j) (fun i => w i j) s) =
                  (θ * w r j) * (hitInd (L j) (transition sc r s bits) - hitInd (L j) s) := by
              by_cases hOld : (L j ∩ s.raw).Nonempty
              · rw [hitTimeWeight_step_of_hit (L j) _ sc r s bits harr_s hOld,
                    hitInd_mono (L j) sc r s bits hOld]
                simp [hitInd, hOld]
              · rw [hitTimeWeight_step_of_zero (L j) _ sc r s bits hOld,
                    hitInd_step_of_zero (L j) sc r s bits hOld]
                have hwZero : hitTimeWeight (L j) (fun i => w i j) s = 0 := ite_eq_right hOld
                have hiZero : hitInd (L j) s = 0 := ite_eq_right hOld
                rw [hwZero, hiZero]
                split_ifs <;> simp
            simp_rw [Finset.mul_sum, hdiff]
            exact one_round_hitExp_le sc r s lines L (fun j => θ * w r j) (pCap r)
              (hinc r) (hshort r) hlong_s (fun j hj => mul_nonneg hθ (hw r j hj))
              (hpCap r) hdisj (hhit r hrq s hreach hact)
          calc
            (∑ bits : sc.grid → Bool, roundLaw sc r s bits *
                (if active (r + 1) (transition sc r s bits) then
                  Real.exp (θ * ∑ j ∈ lines, hitTimeWeight (L j) (fun i => w i j) (transition sc r s bits))
                else 0))
                ≤ ∑ bits : sc.grid → Bool, roundLaw sc r s bits *
                    Real.exp (θ * ∑ j ∈ lines, hitTimeWeight (L j) (fun i => w i j) (transition sc r s bits)) := by
                  refine Finset.sum_le_sum fun bits _ => ?_
                  refine mul_le_mul_of_nonneg_left ?_ (roundLaw_nonneg sc r s bits (hinc r) (hshort r) hlong_s)
                  split_ifs
                  · exact le_rfl
                  · exact Real.exp_nonneg _
            _ = Real.exp (θ * ∑ j ∈ lines, hitTimeWeight (L j) (fun i => w i j) s) *
                  ∑ bits : sc.grid → Bool, roundLaw sc r s bits *
                    Real.exp (θ * ∑ j ∈ lines,
                      (hitTimeWeight (L j) (fun i => w i j) (transition sc r s bits) -
                       hitTimeWeight (L j) (fun i => w i j) s)) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun bits _ => ?_
                  have heq_sum :
                      θ * (∑ j ∈ lines, hitTimeWeight (L j) (fun i => w i j) s) +
                        θ * (∑ j ∈ lines,
                          (hitTimeWeight (L j) (fun i => w i j) (transition sc r s bits) -
                           hitTimeWeight (L j) (fun i => w i j) s)) =
                      θ * ∑ j ∈ lines, hitTimeWeight (L j) (fun i => w i j) (transition sc r s bits) := by
                    rw [← mul_add, ← Finset.sum_add_distrib]
                    congr 1
                    refine Finset.sum_congr rfl fun j _ => by ring
                  calc
                    roundLaw sc r s bits *
                        Real.exp (θ * ∑ j ∈ lines, hitTimeWeight (L j) (fun i => w i j) (transition sc r s bits))
                        = roundLaw sc r s bits *
                            (Real.exp (θ * ∑ j ∈ lines, hitTimeWeight (L j) (fun i => w i j) s) *
                              Real.exp (θ * ∑ j ∈ lines,
                                (hitTimeWeight (L j) (fun i => w i j) (transition sc r s bits) -
                                 hitTimeWeight (L j) (fun i => w i j) s))) := by
                            rw [← Real.exp_add, heq_sum]
                    _ = _ := by ring
            _ ≤ Real.exp (θ * ∑ j ∈ lines, hitTimeWeight (L j) (fun i => w i j) s) * stepExp :=
                  mul_le_mul_of_nonneg_left hone_round (Real.exp_nonneg _)
            _ = stepExp * Real.exp (θ * ∑ j ∈ lines, hitTimeWeight (L j) (fun i => w i j) s) := by ring
        · have hzero : ∀ bits : sc.grid → Bool,
              (if active (r + 1) (transition sc r s bits) then
                Real.exp (θ * ∑ j ∈ lines, hitTimeWeight (L j) (fun i => w i j) (transition sc r s bits))
              else 0) = 0 := fun bits => ite_eq_right fun h' => hact (hactive_mono r s bits h')
          simp [hact, hzero]
      refine hstep_expect.trans ?_
      rw [expectationFrom_const_mul]
      calc
        stepExp * expectationFrom sc (fun s =>
            if active r s then
              Real.exp (θ * ∑ j ∈ lines, hitTimeWeight (L j) (fun i => w i j) s) else 0) r 0 initial
            ≤ stepExp * Real.exp (∑ i ∈ Finset.range r, ∑ j ∈ lines, (Real.exp (θ * w i j) - 1) * pCap i j) :=
              mul_le_mul_of_nonneg_left ihr (Real.exp_nonneg _)
        _ = Real.exp (∑ i ∈ Finset.range (r + 1), ∑ j ∈ lines, (Real.exp (θ * w i j) - 1) * pCap i j) := by
              rw [Finset.sum_range_succ, add_comm, Real.exp_add]
  exact hprefix q le_rfl

/-- Markov tail bound for `S_med(v; q^*)` under `expectationFrom`. -/
theorem sMed_tail_le {J : Type*} [DecidableEq J]
    (sc : Schedule) (q : ℕ) (active : ℕ → State → Prop)
    (lines : Finset J) (L : J → Finset Point) (w : ℕ → J → ℝ) (pCap : ℕ → J → ℝ)
    (θ threshold : ℝ)
    (hinc : ∀ r, 0 ≤ sc.increment r) (hshort : ∀ r v, 0 ≤ sc.shortSurvival r v)
    (hθ : 0 ≤ θ) (hw : ∀ r j, j ∈ lines → 0 ≤ w r j) (hpCap : ∀ r j, j ∈ lines → 0 ≤ pCap r j)
    (hdisj : (↑lines : Set J).PairwiseDisjoint L)
    (hactive_mono : ∀ r s bits, active (r + 1) (transition sc r s bits) → active r s)
    (hhit : ∀ r < q, ∀ s, Reachable sc r 0 initial s → active r s →
      ∀ j ∈ lines, ¬ (L j ∩ s.raw).Nonempty →
        (∑ bits : sc.grid → Bool, roundLaw sc r s bits *
          (if ((L j) ∩ drawn sc r s (liftBits sc.grid bits)).Nonempty then (1 : ℝ) else 0)) ≤
          pCap r j) :
    expectationFrom sc (fun out =>
        if active q out ∧ threshold ≤ ∑ j ∈ lines, hitTimeWeight (L j) (fun r => w r j) out
        then (1 : ℝ) else 0) q 0 initial ≤
      Real.exp (-(θ * threshold) +
        ∑ r ∈ Finset.range q, ∑ j ∈ lines, (Real.exp (θ * w r j) - 1) * pCap r j) := by
  have hexp := stopped_hitTimeExp_expectation_le sc q active lines L w pCap θ hinc hshort hθ hw
    hpCap hdisj hactive_mono hhit
  have hpoint : ∀ out : State,
      (if active q out ∧ threshold ≤ ∑ j ∈ lines, hitTimeWeight (L j) (fun r => w r j) out
       then (1 : ℝ) else 0) ≤
        Real.exp (-(θ * threshold)) *
          (if active q out then Real.exp (θ * ∑ j ∈ lines, hitTimeWeight (L j) (fun r => w r j) out)
           else 0) := by
    intro out
    by_cases hact : active q out
    · by_cases hth : threshold ≤ ∑ j ∈ lines, hitTimeWeight (L j) (fun r => w r j) out
      · rw [ite_eq_left ⟨hact, hth⟩, ite_eq_left hact, ← Real.exp_add]
        exact Real.one_le_exp (by nlinarith)
      · rw [ite_eq_right (fun h => hth h.2), ite_eq_left hact]
        exact mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
    · simp [hact]
  have hle := expectationFrom_le_of_le sc _ _ q 0 initial (fun i _ _ => hinc i)
    (fun i _ _ => hshort i) (fun _ => zero_le_one) hpoint
  rw [expectationFrom_const_mul] at hle
  refine hle.trans ?_
  calc
    Real.exp (-(θ * threshold)) *
        expectationFrom sc (fun out =>
          if active q out then Real.exp (θ * ∑ j ∈ lines, hitTimeWeight (L j) (fun r => w r j) out)
          else 0) q 0 initial
        ≤ Real.exp (-(θ * threshold)) *
            Real.exp (∑ r ∈ Finset.range q, ∑ j ∈ lines, (Real.exp (θ * w r j) - 1) * pCap r j) :=
          mul_le_mul_of_nonneg_left hexp (Real.exp_nonneg _)
    _ = _ := (Real.exp_add _ _).symm

end Prop44Step3SMed

end NibbleMedSupermartingale

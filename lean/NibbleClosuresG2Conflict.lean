import SubPoissonMomentClosures
import NibbleMainTheorem
import NibbleGammaEventOne
import NibbleReachableExpectation

/-! Moment-to-tail bounds for (G2) and conflict deletion in §4.6.
1. Canonical-partition injection on `Fin k -> B`, bounding `(∑_{x ∈ B} 1/(n Z(x)))^k`
   via `SubPoissonMomentClosures.dominance_raw_set_le` (Prop 4.3 & Prop 4.2 Step 2).
2. Geometry, overlap sum bound, Markov tail, and finite union bound for (G2).
3. One-round and cumulative conflict deletion bounds in terms of the active
   neighborhood, ordered codegree, and candidate mass. -/

open GridLineSupports RawNibbleProcess RawNibbleLaw SubPoissonDominance SubPoissonMomentClosures
open NibbleMainTheorem NibbleGammaEventOne
open NibbleReachableExpectation
open scoped BigOperators Classical Topology

namespace NibbleClosuresG2Conflict

section CanonicalPartitionMoment

/-- Canonical representative index in `Fin k` for each fiber of `f : Fin k -> α`. -/
noncomputable def canonRep {k : ℕ} {α : Type*} [DecidableEq α] (f : Fin k → α) (i : Fin k) :
    Fin k :=
  Finset.min' ((Finset.univ : Finset (Fin k)).filter (fun j => f j = f i)) ⟨i, by simp⟩

theorem canonRep_mem {k : ℕ} {α : Type*} [DecidableEq α] (f : Fin k → α) (i : Fin k) :
    f (canonRep f i) = f i := by
  have hmem : canonRep f i ∈ (Finset.univ : Finset (Fin k)).filter (fun j => f j = f i) :=
    Finset.min'_mem _ _
  exact (Finset.mem_filter.mp hmem).2

theorem canonRep_eq_iff {k : ℕ} {α : Type*} [DecidableEq α] (f : Fin k → α) (i j : Fin k) :
    canonRep f i = canonRep f j ↔ f i = f j := by
  constructor
  · intro heq
    rw [← canonRep_mem f i, ← canonRep_mem f j, heq]
  · intro heq
    unfold canonRep
    congr 1
    ext x
    simp [heq]

theorem canonRep_image_card {k : ℕ} {α : Type*} [DecidableEq α] (f : Fin k → α) :
    ((Finset.univ : Finset (Fin k)).image (canonRep f)).card =
      ((Finset.univ : Finset (Fin k)).image f).card := by
  refine Finset.card_bij (fun j _ => f j) ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
  · intro a ha b hb hab
    rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨j, _, rfl⟩
    rw [canonRep_mem f i, canonRep_mem f j] at hab
    exact (canonRep_eq_iff f i j).mpr hab
  · intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
    exact ⟨canonRep f i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, canonRep_mem f i⟩

private noncomputable def packTuple {k : ℕ} {B : Finset Point} (f : Fin k → B) :
    Σ π : Fin k → Fin k, (((Finset.univ : Finset (Fin k)).image π) → B) :=
  ⟨canonRep (fun i => (f i).1), fun r => f r.1⟩

private theorem sigma_image_apply_eq {k : ℕ} {B : Type*}
    {π1 π2 : Fin k → Fin k}
    {fn1 : ((Finset.univ : Finset (Fin k)).image π1) → B}
    {fn2 : ((Finset.univ : Finset (Fin k)).image π2) → B}
    (heq : (⟨π1, fn1⟩ : Σ π, ((Finset.univ : Finset (Fin k)).image π) → B) = ⟨π2, fn2⟩)
    (x : Fin k) (h1 : x ∈ (Finset.univ : Finset (Fin k)).image π1)
    (h2 : x ∈ (Finset.univ : Finset (Fin k)).image π2) :
    fn1 ⟨x, h1⟩ = fn2 ⟨x, h2⟩ := by
  rcases Sigma.ext_iff.mp heq with ⟨rfl, hfn⟩
  have hfun : fn1 = fn2 := eq_of_heq hfn
  subst hfun
  rfl

private theorem packTuple_injective {k : ℕ} {B : Finset Point} :
    Function.Injective (packTuple (k := k) (B := B)) := by
  intro f g hfg
  have hpi : canonRep (fun i => (f i).1) = canonRep (fun i => (g i).1) :=
    congrArg Sigma.fst hfg
  funext i
  apply Subtype.ext
  let x := canonRep (fun j => (f j).1) i
  have h1 : x ∈ (Finset.univ : Finset (Fin k)).image (canonRep (fun j => (f j).1)) :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  have h2 : x ∈ (Finset.univ : Finset (Fin k)).image (canonRep (fun j => (g j).1)) := by
    rw [← hpi]
    exact h1
  have hap := congrArg Subtype.val (sigma_image_apply_eq hfg x h1 h2)
  change (f x).1 = (g x).1 at hap
  have hx_g : x = canonRep (fun j => (g j).1) i := congrFun hpi i
  have hleft : (f x).1 = (f i).1 := canonRep_mem (fun j => (f j).1) i
  have hright : (g (canonRep (fun j => (g j).1) i)).1 = (g i).1 :=
    canonRep_mem (fun j => (g j).1) i
  rw [← hleft, hap, hx_g, hright]

theorem sum_packTuple_le {k : ℕ} {B : Finset Point} (F : ℕ → ℝ) (hF : ∀ j, 0 ≤ F j) :
    (∑ f : Fin k → B, F ((Finset.univ.image (fun i : Fin k => (f i).1)).card)) ≤
      ∑ π : Fin k → Fin k,
        (B.card : ℝ) ^ ((Finset.univ.image π).card) * F ((Finset.univ.image π).card) := by
  let S := (Finset.univ : Finset (Fin k → B)).image (packTuple (k := k) (B := B))
  let G : (Σ π : Fin k → Fin k, (((Finset.univ : Finset (Fin k)).image π) → B)) → ℝ :=
    fun p => F ((Finset.univ.image p.1).card)
  have hsum_img :
      (∑ f : Fin k → B, F ((Finset.univ.image (fun i : Fin k => (f i).1)).card)) =
        ∑ p ∈ S, G p := by
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun f _ => ?_
      dsimp [G, packTuple]
      rw [canonRep_image_card]
    · intro f _ g _ hfg
      exact packTuple_injective hfg
  rw [hsum_img]
  calc
    ∑ p ∈ S, G p ≤ ∑ p : Σ π : Fin k → Fin k, (((Finset.univ : Finset (Fin k)).image π) → B), G p :=
      Finset.sum_le_univ_sum_of_nonneg fun p => hF _
    _ = ∑ π : Fin k → Fin k,
          ∑ _g : ((Finset.univ : Finset (Fin k)).image π) → B, F ((Finset.univ.image π).card) := by
        rw [Fintype.sum_sigma]
    _ = ∑ π : Fin k → Fin k,
          (B.card : ℝ) ^ ((Finset.univ.image π).card) * F ((Finset.univ.image π).card) := by
      refine Finset.sum_congr rfl fun π _ => ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, nsmul_eq_mul]
      push_cast
      rfl

/-- `k`-th moment bound for `∑ x ∈ B, 1_{IsOpen x} / (n Z(x))` using `dominance_raw_set_le_reachable`,
with `hcap` and `hoverlap` restricted to `Reachable` states from `(0, initial)`. -/
theorem inverse_survival_sum_moment_le_reachable (sc : Schedule) (q k : ℕ) (B : Finset Point)
    (active : ℕ → State → Prop) (C0 m_bound : ℝ) (E_bound : ℕ → ℝ)
    (hC0 : 0 < C0) (hm : 0 ≤ m_bound) (hside : 0 < sc.side)
    (hinc : ∀ r, 0 ≤ sc.increment r)
    (hshort_nn : ∀ r v, 0 ≤ sc.shortSurvival r v)
    (hshort_pos : ∀ r < q, ∀ v, 0 < sc.shortSurvival r v)
    (hshort_q : ∀ x ∈ B, 0 < sc.shortSurvival q x ∧ C0⁻¹ ≤ sc.shortSurvival q x)
    (hactive_mono : ∀ r s bits, active (r + 1) (transition sc r s bits) → active r s)
    (hcap : ∀ r < q, ∀ s, Reachable sc r 0 initial s → active r s →
      ∀ w : sc.grid, sampling sc r s w.val ≤ 1 / 2)
    (hinv_le : ∀ out : State, Reachable sc q 0 initial out → active q out →
      ∀ x ∈ B, OpenFlipWitness.IsOpen (out.raw : Set Point) x →
        1 / ((sc.side : ℝ) * compensator sc q out x) ≤ m_bound)
    (hoverlap : ∀ U : Finset Point, U ⊆ B → U.card ≤ k →
      ∀ r < q, ∀ s, Reachable sc r 0 initial s → active r s →
        roundOverlapCost sc r s ∅ U ≤ E_bound r) :
    expectationFrom sc (fun out =>
        if active q out then
          (∑ x ∈ B, if OpenFlipWitness.IsOpen (out.raw : Set Point) x then
            1 / ((sc.side : ℝ) * compensator sc q out x) else 0) ^ k
        else 0) q 0 initial ≤
      ((k : ℝ) ^ k) * (max (C0 / sc.side * B.card) m_bound) ^ k *
        Real.exp (∑ j ∈ Finset.range q, E_bound j) := by
  let M : ℝ := max (C0 / sc.side * B.card) m_bound
  have hM_nn : 0 ≤ M := le_max_of_le_right hm
  have hE_nn : 0 ≤ Real.exp (∑ j ∈ Finset.range q, E_bound j) := Real.exp_nonneg _
  have hC_inv : ∀ out : State, Reachable sc q 0 initial out → active q out →
      ∀ x ∈ B, OpenFlipWitness.IsOpen (out.raw : Set Point) x →
        1 / ((sc.side : ℝ) * compensator sc q out x) ≤ (C0 / sc.side) * (out.longSurvival x)⁻¹ := by
    intro out hreach hact x hx _
    have hlong_nn := reachable_longSurvival_nonneg sc q 0 initial out hreach (fun _ => zero_le_one) x
    have hsx := (hshort_q x hx).2
    have hspos := (hshort_q x hx).1
    have hcomp : compensator sc q out x = sc.shortSurvival q x * out.longSurvival x := rfl
    rw [hcomp]
    by_cases hlz : out.longSurvival x = 0
    · simp [hlz]
    · have hl_pos : 0 < out.longSurvival x := lt_of_le_of_ne hlong_nn (Ne.symm hlz)
      have hside_pos : (0 : ℝ) < sc.side := by exact_mod_cast hside
      calc
        1 / ((sc.side : ℝ) * (sc.shortSurvival q x * out.longSurvival x))
            = ((sc.shortSurvival q x)⁻¹ / sc.side) * (out.longSurvival x)⁻¹ := by
                field_simp [hside_pos.ne', hspos.ne', hl_pos.ne']
        _ ≤ (C0 / sc.side) * (out.longSurvival x)⁻¹ := by
                refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hlong_nn)
                refine div_le_div_of_nonneg_right ?_ hside_pos.le
                exact inv_le_of_inv_le₀ (by positivity) hsx
  let termFn : (Fin k → B) → State → ℝ := fun f out =>
    let U := (Finset.univ : Finset (Fin k)).image (fun i => (f i).1)
    (C0 / sc.side) ^ U.card * m_bound ^ (k - U.card) *
      (if active q out ∧ (∀ x ∈ U, OpenFlipWitness.IsOpen (out.raw : Set Point) x) then
        ∏ x ∈ U, (out.longSurvival x)⁻¹ else 0)
  have hpoint_reach : ∀ out : State, Reachable sc q 0 initial out →
      (if active q out then
          (∑ x ∈ B, if OpenFlipWitness.IsOpen (out.raw : Set Point) x then
            1 / ((sc.side : ℝ) * compensator sc q out x) else 0) ^ k
        else 0) ≤
      ∑ f : Fin k → B, termFn f out := by
    intro out hreach
    by_cases hact : active q out
    · simp only [hact, ↓reduceIte]
      have hsum_eq :
          (∑ x ∈ B, if OpenFlipWitness.IsOpen (out.raw : Set Point) x then
            1 / ((sc.side : ℝ) * compensator sc q out x) else 0) =
          ∑ x : B, if OpenFlipWitness.IsOpen (out.raw : Set Point) x.1 then
            1 / ((sc.side : ℝ) * compensator sc q out x.1) else 0 := by
        rw [← Finset.sum_attach B (fun x =>
          if OpenFlipWitness.IsOpen (out.raw : Set Point) x then
            1 / ((sc.side : ℝ) * compensator sc q out x) else 0), Finset.univ_eq_attach]
      rw [hsum_eq, Fintype.sum_pow]
      refine Finset.sum_le_sum fun f _ => ?_
      dsimp only [termFn]
      let U := (Finset.univ : Finset (Fin k)).image (fun i => (f i).1)
      change _ ≤ (C0 / sc.side) ^ U.card * m_bound ^ (k - U.card) *
        (if active q out ∧ (∀ x ∈ U, OpenFlipWitness.IsOpen (out.raw : Set Point) x) then
          ∏ x ∈ U, (out.longSurvival x)⁻¹ else 0)
      by_cases hall : ∀ x ∈ U, OpenFlipWitness.IsOpen (out.raw : Set Point) x
      · rw [ite_eq_left ⟨hact, hall⟩]
        have hlong_nn := reachable_longSurvival_nonneg sc q 0 initial out hreach (fun _ => zero_le_one)
        have hf_open : ∀ i : Fin k, OpenFlipWitness.IsOpen (out.raw : Set Point) (f i).1 :=
          fun i => hall (f i).1 (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
        have hpick : ∀ x ∈ U, ∃ i : Fin k, (f i).1 = x := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨i, _, hi⟩
          exact ⟨i, hi⟩
        choose rep hrep using hpick
        let reps : Finset (Fin k) := U.attach.image fun x => rep x.1 x.2
        have hreps_inj : ∀ x y : U, rep x.1 x.2 = rep y.1 y.2 → x = y := by
          intro x y hxy
          apply Subtype.ext
          rw [← hrep x.1 x.2, ← hrep y.1 y.2, hxy]
        have hreps_card : reps.card = U.card := by
          rw [Finset.card_image_of_injective _ hreps_inj, Finset.card_attach]
        have hprod_split :
            (∏ i : Fin k, if OpenFlipWitness.IsOpen (out.raw : Set Point) (f i).1 then
              1 / ((sc.side : ℝ) * compensator sc q out (f i).1) else 0) =
            (∏ i ∈ reps, 1 / ((sc.side : ℝ) * compensator sc q out (f i).1)) *
              (∏ i ∈ (Finset.univ \ reps), 1 / ((sc.side : ℝ) * compensator sc q out (f i).1)) := by
          have h1 : ∀ i : Fin k,
              (if OpenFlipWitness.IsOpen (out.raw : Set Point) (f i).1 then
                1 / ((sc.side : ℝ) * compensator sc q out (f i).1) else 0) =
              1 / ((sc.side : ℝ) * compensator sc q out (f i).1) := fun i => ite_eq_left (hf_open i)
          simp_rw [h1]
          exact (Finset.prod_sdiff (Finset.subset_univ reps)).symm.trans (mul_comm _ _)
        rw [hprod_split]
        have hfirst :
            (∏ i ∈ reps, 1 / ((sc.side : ℝ) * compensator sc q out (f i).1)) ≤
              (C0 / sc.side) ^ U.card * (∏ x ∈ U, (out.longSurvival x)⁻¹) := by
          have hterm1 : ∀ i ∈ reps, 1 / ((sc.side : ℝ) * compensator sc q out (f i).1) ≤
              (C0 / sc.side) * (out.longSurvival (f i).1)⁻¹ :=
            fun i _ => hC_inv out hreach hact (f i).1 (f i).2 (hf_open i)
          have hnn1 : ∀ i ∈ reps, 0 ≤ 1 / ((sc.side : ℝ) * compensator sc q out (f i).1) := fun i _ =>
            div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _)
              (mul_nonneg (hshort_q (f i).1 (f i).2).1.le (hlong_nn _)))
          calc
            _ ≤ ∏ i ∈ reps, ((C0 / sc.side) * (out.longSurvival (f i).1)⁻¹) :=
              Finset.prod_le_prod₀ hnn1 hterm1
            _ = (C0 / sc.side) ^ reps.card * ∏ i ∈ reps, (out.longSurvival (f i).1)⁻¹ := by
              rw [Finset.prod_mul_distrib, Finset.prod_const]
            _ = (C0 / sc.side) ^ U.card * ∏ x ∈ U, (out.longSurvival x)⁻¹ := by
              rw [hreps_card]
              congr 1
              refine Finset.prod_bij (fun i _ => (f i).1) ?_ ?_ ?_ (fun _ _ => rfl)
              · intro i _
                exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
              · intro i hi j hj hij
                rcases Finset.mem_image.mp hi with ⟨x, _, rfl⟩
                rcases Finset.mem_image.mp hj with ⟨y, _, rfl⟩
                rw [hrep x.1 x.2, hrep y.1 y.2] at hij
                have hxy : x = y := Subtype.ext hij
                subst y
                rfl
              · intro x hx
                exact ⟨rep x hx, Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩, hrep x hx⟩
        have hsecond :
            (∏ i ∈ (Finset.univ \ reps), 1 / ((sc.side : ℝ) * compensator sc q out (f i).1)) ≤
              m_bound ^ (k - U.card) := by
          have hterm2 : ∀ i ∈ (Finset.univ \ reps),
              1 / ((sc.side : ℝ) * compensator sc q out (f i).1) ≤ m_bound :=
            fun i _ => hinv_le out hreach hact (f i).1 (f i).2 (hf_open i)
          have hnn2 : ∀ i ∈ (Finset.univ \ reps),
              0 ≤ 1 / ((sc.side : ℝ) * compensator sc q out (f i).1) := fun i _ =>
            div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _)
              (mul_nonneg (hshort_q (f i).1 (f i).2).1.le (hlong_nn _)))
          have hcard_diff : (Finset.univ \ reps).card = k - U.card := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ reps), Finset.card_univ,
              Fintype.card_fin, hreps_card]
          calc
            _ ≤ ∏ _i ∈ (Finset.univ \ reps), m_bound := Finset.prod_le_prod₀ hnn2 hterm2
            _ = m_bound ^ (k - U.card) := by rw [Finset.prod_const, hcard_diff]
        calc
          (∏ i ∈ reps, 1 / ((sc.side : ℝ) * compensator sc q out (f i).1)) *
              (∏ i ∈ (Finset.univ \ reps), 1 / ((sc.side : ℝ) * compensator sc q out (f i).1))
              ≤ ((C0 / sc.side) ^ U.card * ∏ x ∈ U, (out.longSurvival x)⁻¹) * m_bound ^ (k - U.card) :=
            mul_le_mul hfirst hsecond (Finset.prod_nonneg fun i _ =>
              div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _)
                (mul_nonneg (hshort_q (f i).1 (f i).2).1.le (hlong_nn _))))
              (mul_nonneg (pow_nonneg (by positivity) _) (Finset.prod_nonneg fun x _ => inv_nonneg.mpr (hlong_nn x)))
          _ = (C0 / sc.side) ^ U.card * m_bound ^ (k - U.card) * ∏ x ∈ U, (out.longSurvival x)⁻¹ := by ring
      · rw [ite_eq_right (fun h => hall h.2), mul_zero]
        push Not at hall
        rcases hall with ⟨x, hxU, hxNot⟩
        rcases Finset.mem_image.mp hxU with ⟨i0, _, hi0⟩
        rw [← hi0] at hxNot
        rw [Finset.prod_eq_zero (Finset.mem_univ i0) (ite_eq_right hxNot)]
    · simp only [hact, ↓reduceIte]
      have hlong_nn := reachable_longSurvival_nonneg sc q 0 initial out hreach (fun _ => zero_le_one)
      refine Finset.sum_nonneg fun f _ => mul_nonneg
        (mul_nonneg (pow_nonneg (by positivity) _) (pow_nonneg hm _)) ?_
      split_ifs
      · exact Finset.prod_nonneg fun x _ => inv_nonneg.mpr (hlong_nn x)
      · exact le_rfl
  have hdom_f : ∀ f : Fin k → B,
      expectationFrom sc (termFn f) q 0 initial ≤
        ((C0 / sc.side) ^ ((Finset.univ : Finset (Fin k)).image (fun i => (f i).1)).card *
          m_bound ^ (k - ((Finset.univ : Finset (Fin k)).image (fun i => (f i).1)).card)) *
          Real.exp (∑ j ∈ Finset.range q, E_bound j) := by
    intro f
    let U := (Finset.univ : Finset (Fin k)).image (fun i => (f i).1)
    have hU_sub : U ⊆ B := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, hi⟩
      rw [← hi]
      exact (f i).2
    have hU_card : U.card ≤ k :=
      (Finset.card_image_le (f := fun i : Fin k => (f i).1) (s := Finset.univ)).trans_eq
        (by rw [Finset.card_univ, Fintype.card_fin])
    have hE : ∀ roundOf : Point → ℕ, (∀ u ∈ (∅ : Finset Point), roundOf u < q) →
        ∀ r < q, ∀ s, Reachable sc r 0 initial s → active r s →
          roundOverlapCost sc r s (takeAt ∅ roundOf r) (openAt ∅ U roundOf (r + 1)) ≤ E_bound r := by
      intro _ _ r hr s hreach hs
      simpa [takeAt, openAt, takeAfter] using hoverlap U hU_sub hU_card r hr s hreach hs
    have hdom := dominance_raw_set_le_reachable sc q ∅ U active C0 E_bound
      (Finset.disjoint_empty_left U) hC0 hside (fun r hr => hinc r)
      hshort_pos (fun _ _ _ hu => (Finset.notMem_empty _ hu).elim)
      hactive_mono hcap hE
    simp only [Finset.card_empty, pow_zero, one_mul, Finset.empty_subset, true_and] at hdom
    have hconst : expectationFrom sc (termFn f) q 0 initial =
        ((C0 / sc.side) ^ U.card * m_bound ^ (k - U.card)) *
          expectationFrom sc (fun out =>
            if active q out ∧ (∀ x ∈ U, OpenFlipWitness.IsOpen (out.raw : Set Point) x) then
              ∏ x ∈ U, (out.longSurvival x)⁻¹ else 0) q 0 initial := by
      exact expectationFrom_const_mul sc ((C0 / sc.side) ^ U.card * m_bound ^ (k - U.card))
        (fun out => if active q out ∧ (∀ x ∈ U, OpenFlipWitness.IsOpen (out.raw : Set Point) x) then
          ∏ x ∈ U, (out.longSurvival x)⁻¹ else 0) q 0 initial
    rw [hconst]
    exact mul_le_mul_of_nonneg_left hdom (mul_nonneg (pow_nonneg (by positivity) _) (pow_nonneg hm _))
  have hE1 :
      expectationFrom sc (fun out =>
          if active q out then
            (∑ x ∈ B, if OpenFlipWitness.IsOpen (out.raw : Set Point) x then
              1 / ((sc.side : ℝ) * compensator sc q out x) else 0) ^ k
          else 0) q 0 initial ≤
        ∑ f : Fin k → B, expectationFrom sc (termFn f) q 0 initial := by
    have hle := expectationFrom_le_of_reachable sc _ (fun out => ∑ f : Fin k → B, termFn f out)
      q 0 initial (fun r _ _ => hinc r) (fun r _ _ v => hshort_nn r v) (fun _ => zero_le_one)
      (fun out hreach => hpoint_reach out hreach)
    refine hle.trans_eq ?_
    exact expectationFrom_sum sc Finset.univ termFn q 0 initial
  let F : ℕ → ℝ := fun j => (C0 / sc.side) ^ j * m_bound ^ (k - j)
  have hF_nn : ∀ j, 0 ≤ F j := fun j => mul_nonneg (pow_nonneg (by positivity) _) (pow_nonneg hm _)
  calc
    expectationFrom sc (fun out =>
        if active q out then
          (∑ x ∈ B, if OpenFlipWitness.IsOpen (out.raw : Set Point) x then
            1 / ((sc.side : ℝ) * compensator sc q out x) else 0) ^ k
        else 0) q 0 initial
        ≤ ∑ f : Fin k → B, F ((Finset.univ.image (fun i : Fin k => (f i).1)).card) *
            Real.exp (∑ j ∈ Finset.range q, E_bound j) :=
          hE1.trans (Finset.sum_le_sum fun f _ => hdom_f f)
    _ = (∑ f : Fin k → B, F ((Finset.univ.image (fun i : Fin k => (f i).1)).card)) *
          Real.exp (∑ j ∈ Finset.range q, E_bound j) := by
          rw [← Finset.sum_mul]
    _ ≤ (∑ π : Fin k → Fin k,
          (B.card : ℝ) ^ ((Finset.univ.image π).card) * F ((Finset.univ.image π).card)) *
          Real.exp (∑ j ∈ Finset.range q, E_bound j) :=
          mul_le_mul_of_nonneg_right (sum_packTuple_le F hF_nn) hE_nn
    _ ≤ (∑ _π : Fin k → Fin k, M ^ k) * Real.exp (∑ j ∈ Finset.range q, E_bound j) := by
          apply mul_le_mul_of_nonneg_right _ hE_nn
          apply Finset.sum_le_sum
          intro π _
          let j := (Finset.univ.image π).card
          have hj_le : j ≤ k := by
            exact (Finset.card_image_le (f := π) (s := Finset.univ)).trans_eq
              (by rw [Finset.card_univ, Fintype.card_fin])
          have hsub : k = j + (k - j) := (Nat.add_sub_of_le hj_le).symm
          have hB0 : 0 ≤ C0 / (sc.side : ℝ) * (B.card : ℝ) :=
            mul_nonneg (div_nonneg hC0.le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
          calc
            (B.card : ℝ) ^ j * ((C0 / sc.side) ^ j * m_bound ^ (k - j))
                = (C0 / sc.side * B.card) ^ j * m_bound ^ (k - j) := by
                    rw [mul_pow]; ring
            _ ≤ M ^ j * M ^ (k - j) :=
                mul_le_mul (pow_le_pow_left₀ hB0 (le_max_left _ _) j)
                  (pow_le_pow_left₀ hm (le_max_right _ _) (k - j))
                  (pow_nonneg hm _) (pow_nonneg hM_nn _)
            _ = M ^ k := by rw [← pow_add, ← hsub]
    _ = ((k : ℝ) ^ k) * M ^ k * Real.exp (∑ j ∈ Finset.range q, E_bound j) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          rfl

/-- `k`-th moment bound for `∑ x ∈ B, 1_{IsOpen x} / (n Z(x))` using `dominance_raw_set_le`. -/
theorem inverse_survival_sum_moment_le (sc : Schedule) (q k : ℕ) (B : Finset Point)
    (active : ℕ → State → Prop) (C0 m_bound : ℝ) (E_bound : ℕ → ℝ)
    (hC0 : 0 < C0) (hm : 0 ≤ m_bound) (hside : 0 < sc.side)
    (hinc : ∀ r, 0 ≤ sc.increment r)
    (hshort_nn : ∀ r v, 0 ≤ sc.shortSurvival r v)
    (hshort_pos : ∀ r < q, ∀ v, 0 < sc.shortSurvival r v)
    (hshort_q : ∀ x ∈ B, 0 < sc.shortSurvival q x ∧ C0⁻¹ ≤ sc.shortSurvival q x)
    (hactive_mono : ∀ r s bits, active (r + 1) (transition sc r s bits) → active r s)
    (hcap : ∀ r < q, ∀ s, active r s → ∀ w : sc.grid, sampling sc r s w.val ≤ 1 / 2)
    (hinv_le : ∀ out : State, Reachable sc q 0 initial out → active q out →
      ∀ x ∈ B, OpenFlipWitness.IsOpen (out.raw : Set Point) x →
        1 / ((sc.side : ℝ) * compensator sc q out x) ≤ m_bound)
    (hoverlap : ∀ U : Finset Point, U ⊆ B → U.card ≤ k →
      ∀ r < q, ∀ s, active r s → roundOverlapCost sc r s ∅ U ≤ E_bound r) :
    expectationFrom sc (fun out =>
        if active q out then
          (∑ x ∈ B, if OpenFlipWitness.IsOpen (out.raw : Set Point) x then
            1 / ((sc.side : ℝ) * compensator sc q out x) else 0) ^ k
        else 0) q 0 initial ≤
      ((k : ℝ) ^ k) * (max (C0 / sc.side * B.card) m_bound) ^ k *
        Real.exp (∑ j ∈ Finset.range q, E_bound j) :=
  inverse_survival_sum_moment_le_reachable sc q k B active C0 m_bound E_bound hC0 hm hside
    hinc hshort_nn hshort_pos hshort_q hactive_mono
    (fun r hr s _ hact => hcap r hr s hact)
    hinv_le
    (fun U hU hUc r hr s _ hact => hoverlap U hU hUc r hr s hact)

end CanonicalPartitionMoment

section G2Closure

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

private theorem empty_overlapCost_le {ι : Type*} [DecidableEq ι]
    (p : ι → ℝ) (sets : List (Finset ι)) (cap : ℝ) (hcap0 : 0 ≤ cap) (hp : ∀ x, 0 ≤ p x)
    (hpair : sets.Pairwise (fun f g => (∑ x ∈ f ∩ g, 2 * p x) ≤ cap)) :
    NibbleOverlapFactors.overlapCost p ∅ sets ≤ (sets.length : ℝ) ^ 2 * cap := by
  induction sets with
  | nil => simp [NibbleOverlapFactors.overlapCost]
  | cons f tail ih =>
    obtain ⟨hf, ht⟩ := List.pairwise_cons.mp hpair
    have hhead := weighted_inter_unions_le (fun x => 2 * p x) f tail cap
      (fun x => mul_nonneg (by norm_num) (hp x)) hf
    simp only [NibbleOverlapFactors.overlapCost, Finset.union_empty, List.length_cons,
      Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ (tail.length : ℝ) ^ 2 * cap + (tail.length : ℝ) * cap := add_le_add (ih ht) hhead
      _ ≤ _ := by nlinarith only [hcap0, mul_nonneg (Nat.cast_nonneg (α := ℝ) tail.length) hcap0]

set_option maxHeartbeats 600000 in
/-- A bound on the total Bernoulli weight of a blocker-pair intersection is
enough for the pure open-set moment. This retains the weighted line cap for
collinear blockers while allowing cardinality bounds for off-line blockers. -/
theorem g2_roundOverlapCost_le (sc : Schedule) (t : ℕ) (s : State) (U : Finset Point)
    (k : ℕ) {cap : ℝ} (hU : U.card ≤ k) (hcap0 : 0 ≤ cap)
    (hp : ∀ x, 0 ≤ sampling sc t s x)
    (hpair : ∀ a ∈ U, ∀ b ∈ U, a ≠ b →
      (∑ x ∈ longBlockers sc t s a ∩ longBlockers sc t s b, 2 * sampling sc t s x) ≤ cap) :
    roundOverlapCost sc t s ∅ U ≤ (k : ℝ) ^ 2 * cap := by
  have hEmpty : liftGrid sc.grid ∅ = ∅ := by ext x; simp [mem_liftGrid]
  rw [roundOverlapCost, hEmpty]
  have hlen : (roundBlockerSets sc t s U).length = U.card := by
    simp [roundBlockerSets]
  have hlist : (roundBlockerSets sc t s U).Pairwise
      (fun f g => (∑ x ∈ f ∩ g, 2 * sampling sc t s x.val) ≤ cap) := by
    rw [roundBlockerSets, List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (Finset.nodup_toList U)
    intro a b ha hb hab
    have hSubset : longBlockers sc t s a ∩ longBlockers sc t s b ⊆ sc.grid :=
      fun x hx => longBlockers_subset_grid sc t s a (Finset.mem_inter.mp hx).1
    have hinter : liftGrid sc.grid (longBlockers sc t s a) ∩
        liftGrid sc.grid (longBlockers sc t s b) =
        liftGrid sc.grid (longBlockers sc t s a ∩ longBlockers sc t s b) := by
      ext x
      simp [mem_liftGrid]
    rw [hinter]
    refine le_trans ?_ (hpair a (Finset.mem_toList.mp ha) b (Finset.mem_toList.mp hb) hab)
    apply le_of_eq
    refine Finset.sum_bij (fun x _ => x.val) (fun x hx => (mem_liftGrid _ _ x).mp hx)
      (fun _ _ _ _ h => Subtype.ext h) ?_ (fun _ _ => rfl)
    intro x hx
    exact ⟨⟨x, hSubset hx⟩, (mem_liftGrid _ _ _).mpr hx, rfl⟩
  have hcost := empty_overlapCost_le (fun x : sc.grid => sampling sc t s x.val)
    (roundBlockerSets sc t s U) cap hcap0 (fun x => hp x.val) hlist
  refine hcost.trans ?_
  rw [hlen]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (by exact_mod_cast hU) 2) hcap0

/-- The Tier-3 line size bound, for any subset of the grid line, including
the intersection with an active or future rectangle. -/
theorem g2_line_card_le (n : ℕ) (B : Finset Point) (v d : Point) {η : ℝ}
    (hn : 1 ≤ n) (hη : η ≤ 4) (hprimitive : Int.gcd d.1 d.2 = 1)
    (hlarge : (n : ℝ) ^ (η / 4) ≤ (PrimitiveLineHarmonic.step d : ℝ))
    (hgrid : ∀ w ∈ B, PrimitiveLineHitting.inGrid n w)
    (hline : ∀ w ∈ B, PrimitiveLineDivisors.detFromLine v d w = 0) :
    (B.card : ℝ) ≤ 2 * (n : ℝ) ^ (1 - η / 4) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hn1
  have hstep : (0 : ℝ) < PrimitiveLineHarmonic.step d :=
    (Real.rpow_pos_of_pos hn0 _).trans_le hlarge
  have hcard := PrimitiveLineHitting.line_grid_card_mul_step_lt v d n B hprimitive
    (by exact_mod_cast hstep) hgrid hline
  have hcardR : (B.card : ℝ) * (PrimitiveLineHarmonic.step d : ℝ) <
      (n : ℝ) + (PrimitiveLineHarmonic.step d : ℝ) := by exact_mod_cast hcard
  have hdiv : (B.card : ℝ) ≤ (n : ℝ) / (PrimitiveLineHarmonic.step d : ℝ) + 1 := by
    have hb : (B.card : ℝ) - 1 ≤ (n : ℝ) / (PrimitiveLineHarmonic.step d : ℝ) :=
      (le_div_iff₀ hstep).mpr (by linarith only [hcardR])
    linarith only [hb]
  have hpow : 1 ≤ (n : ℝ) ^ (1 - η / 4) := Real.one_le_rpow hn1 (by linarith)
  calc
    _ ≤ (n : ℝ) / (PrimitiveLineHarmonic.step d : ℝ) + 1 := hdiv
    _ ≤ (n : ℝ) / ((n : ℝ) ^ (η / 4)) + 1 :=
      add_le_add (div_le_div_of_nonneg_left hn0.le (Real.rpow_pos_of_pos hn0 _) hlarge) le_rfl
    _ = (n : ℝ) ^ (1 - η / 4) + 1 := by
      rw [Real.rpow_sub hn0, Real.rpow_one]
    _ ≤ _ := by linarith only [hpow]

/-- Proposition 4.3 (G2 line tail via `k`-th moment and Markov's inequality),
with `hcap` and `hoverlap` restricted to `Reachable` states from `(0, initial)`. -/
theorem g2_line_tail_le_reachable (sc : Schedule) (q k : ℕ) (B : Finset Point)
    (active : ℕ → State → Prop) (C0 m_bound threshold : ℝ) (E_bound : ℕ → ℝ)
    (hC0 : 0 < C0) (hm : 0 ≤ m_bound) (hthresh : 0 < threshold) (hside : 0 < sc.side)
    (hinc : ∀ r, 0 ≤ sc.increment r)
    (hshort_nn : ∀ r v, 0 ≤ sc.shortSurvival r v)
    (hshort_pos : ∀ r < q, ∀ v, 0 < sc.shortSurvival r v)
    (hshort_q : ∀ x ∈ B, 0 < sc.shortSurvival q x ∧ C0⁻¹ ≤ sc.shortSurvival q x)
    (hactive_mono : ∀ r s bits, active (r + 1) (transition sc r s bits) → active r s)
    (hcap : ∀ r < q, ∀ s, Reachable sc r 0 initial s → active r s →
      ∀ w : sc.grid, sampling sc r s w.val ≤ 1 / 2)
    (hinv_le : ∀ out : State, Reachable sc q 0 initial out → active q out →
      ∀ x ∈ B, OpenFlipWitness.IsOpen (out.raw : Set Point) x →
        1 / ((sc.side : ℝ) * compensator sc q out x) ≤ m_bound)
    (hoverlap : ∀ U : Finset Point, U ⊆ B → U.card ≤ k →
      ∀ r < q, ∀ s, Reachable sc r 0 initial s → active r s →
        roundOverlapCost sc r s ∅ U ≤ E_bound r) :
    expectationFrom sc (fun out =>
        if active q out ∧ threshold ≤ ∑ x ∈ B,
            if OpenFlipWitness.IsOpen (out.raw : Set Point) x then
              1 / ((sc.side : ℝ) * compensator sc q out x) else 0
        then (1 : ℝ) else 0) q 0 initial ≤
      ((k : ℝ) ^ k) * (max (C0 / sc.side * B.card) m_bound) ^ k *
        Real.exp (∑ j ∈ Finset.range q, E_bound j) / threshold ^ k := by
  have hmom := inverse_survival_sum_moment_le_reachable sc q k B active C0 m_bound E_bound
    hC0 hm hside hinc hshort_nn hshort_pos hshort_q hactive_mono hcap hinv_le hoverlap
  have hpoint : ∀ out : State, Reachable sc q 0 initial out →
      (if active q out ∧ threshold ≤ ∑ x ∈ B,
          if OpenFlipWitness.IsOpen (out.raw : Set Point) x then
            1 / ((sc.side : ℝ) * compensator sc q out x) else 0
        then (1 : ℝ) else 0) ≤
      (if active q out then
          (∑ x ∈ B, if OpenFlipWitness.IsOpen (out.raw : Set Point) x then
            1 / ((sc.side : ℝ) * compensator sc q out x) else 0) ^ k
        else 0) / threshold ^ k := by
    intro out hreach
    have hlong_nn := reachable_longSurvival_nonneg sc q 0 initial out hreach (fun _ => zero_le_one)
    have hsum_nn : 0 ≤ ∑ x ∈ B, if OpenFlipWitness.IsOpen (out.raw : Set Point) x then
        1 / ((sc.side : ℝ) * compensator sc q out x) else 0 :=
      Finset.sum_nonneg fun x _ => by
        split_ifs
        · exact div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _)
            (mul_nonneg (hshort_nn q x) (hlong_nn x)))
        · exact le_rfl
    by_cases hact : active q out
    · by_cases hth : threshold ≤ ∑ x ∈ B, if OpenFlipWitness.IsOpen (out.raw : Set Point) x then
          1 / ((sc.side : ℝ) * compensator sc q out x) else 0
      · simp only [hact, hth, and_self, ↓reduceIte]
        rw [one_le_div (pow_pos hthresh k)]
        exact pow_le_pow_left₀ hthresh.le hth k
      · simp only [hact, hth, and_false, ↓reduceIte]
        exact div_nonneg (pow_nonneg hsum_nn k) (pow_nonneg hthresh.le k)
    · simp [hact]
  have hle := expectationFrom_le_of_reachable sc _ _ q 0 initial (fun r _ _ => hinc r)
    (fun r _ _ v => hshort_nn r v) (fun _ => zero_le_one) hpoint
  have hdiv_eq :
      expectationFrom sc (fun out => (if active q out then
          (∑ x ∈ B, if OpenFlipWitness.IsOpen (out.raw : Set Point) x then
            1 / ((sc.side : ℝ) * compensator sc q out x) else 0) ^ k
        else 0) / threshold ^ k) q 0 initial =
      expectationFrom sc (fun out => if active q out then
          (∑ x ∈ B, if OpenFlipWitness.IsOpen (out.raw : Set Point) x then
            1 / ((sc.side : ℝ) * compensator sc q out x) else 0) ^ k
        else 0) q 0 initial / threshold ^ k := by
    simp_rw [div_eq_mul_inv, mul_comm _ ((threshold ^ k)⁻¹)]
    rw [expectationFrom_const_mul]
  rw [hdiv_eq] at hle
  exact hle.trans (div_le_div_of_nonneg_right hmom (pow_nonneg hthresh.le k))

/-- Proposition 4.3 (G2 line tail via `k`-th moment and Markov's inequality). -/
theorem g2_line_tail_le (sc : Schedule) (q k : ℕ) (B : Finset Point)
    (active : ℕ → State → Prop) (C0 m_bound threshold : ℝ) (E_bound : ℕ → ℝ)
    (hC0 : 0 < C0) (hm : 0 ≤ m_bound) (hthresh : 0 < threshold) (hside : 0 < sc.side)
    (hinc : ∀ r, 0 ≤ sc.increment r)
    (hshort_nn : ∀ r v, 0 ≤ sc.shortSurvival r v)
    (hshort_pos : ∀ r < q, ∀ v, 0 < sc.shortSurvival r v)
    (hshort_q : ∀ x ∈ B, 0 < sc.shortSurvival q x ∧ C0⁻¹ ≤ sc.shortSurvival q x)
    (hactive_mono : ∀ r s bits, active (r + 1) (transition sc r s bits) → active r s)
    (hcap : ∀ r < q, ∀ s, active r s → ∀ w : sc.grid, sampling sc r s w.val ≤ 1 / 2)
    (hinv_le : ∀ out : State, Reachable sc q 0 initial out → active q out →
      ∀ x ∈ B, OpenFlipWitness.IsOpen (out.raw : Set Point) x →
        1 / ((sc.side : ℝ) * compensator sc q out x) ≤ m_bound)
    (hoverlap : ∀ U : Finset Point, U ⊆ B → U.card ≤ k →
      ∀ r < q, ∀ s, active r s → roundOverlapCost sc r s ∅ U ≤ E_bound r) :
    expectationFrom sc (fun out =>
        if active q out ∧ threshold ≤ ∑ x ∈ B,
            if OpenFlipWitness.IsOpen (out.raw : Set Point) x then
              1 / ((sc.side : ℝ) * compensator sc q out x) else 0
        then (1 : ℝ) else 0) q 0 initial ≤
      ((k : ℝ) ^ k) * (max (C0 / sc.side * B.card) m_bound) ^ k *
        Real.exp (∑ j ∈ Finset.range q, E_bound j) / threshold ^ k :=
  g2_line_tail_le_reachable sc q k B active C0 m_bound threshold E_bound hC0 hm hthresh hside
    hinc hshort_nn hshort_pos hshort_q hactive_mono
    (fun r hr s _ hact => hcap r hr s hact)
    hinv_le
    (fun U hU hUc r hr s _ hact => hoverlap U hU hUc r hr s hact)

/-- Union bound over any finite family of `(G2)` checks across rounds `q < R`. -/
theorem g2_union_tail_le {J : Type*} (checks : ℕ → Finset J)
    (B : ℕ → J → Finset Point) (sc : Schedule) (R : ℕ)
    (active : ℕ → State → Prop) (failBound : ℕ → J → ℝ)
    (hinc : ∀ r, 0 ≤ sc.increment r) (hshort_nn : ∀ r v, 0 ≤ sc.shortSurvival r v)
    (threshold : ℝ)
    (hcheck : ∀ q < R, ∀ j ∈ checks q,
      expectationFrom sc (fun out =>
        if active q out ∧ threshold ≤ ∑ x ∈ B q j,
            if OpenFlipWitness.IsOpen (out.raw : Set Point) x then
              1 / ((sc.side : ℝ) * compensator sc q out x) else 0
        then (1 : ℝ) else 0) q 0 initial ≤ failBound q j) :
    (∑ q ∈ Finset.range R, expectationFrom sc (fun out =>
        if active q out ∧ ∃ j ∈ checks q, threshold ≤ ∑ x ∈ B q j,
            if OpenFlipWitness.IsOpen (out.raw : Set Point) x then
              1 / ((sc.side : ℝ) * compensator sc q out x) else 0
        then (1 : ℝ) else 0) q 0 initial) ≤
      ∑ q ∈ Finset.range R, ∑ j ∈ checks q, failBound q j := by
  apply Finset.sum_le_sum
  intro q hq
  have hqR := Finset.mem_range.mp hq
  have hpoint : ∀ out : State,
      (if active q out ∧ ∃ j ∈ checks q, threshold ≤ ∑ x ∈ B q j,
          if OpenFlipWitness.IsOpen (out.raw : Set Point) x then
            1 / ((sc.side : ℝ) * compensator sc q out x) else 0
        then (1 : ℝ) else 0) ≤
      ∑ j ∈ checks q,
        if active q out ∧ threshold ≤ ∑ x ∈ B q j,
            if OpenFlipWitness.IsOpen (out.raw : Set Point) x then
              1 / ((sc.side : ℝ) * compensator sc q out x) else 0
        then (1 : ℝ) else 0 := by
    intro out
    have hnn : ∀ j ∈ checks q, (0 : ℝ) ≤
        if active q out ∧ threshold ≤ ∑ x ∈ B q j,
            if OpenFlipWitness.IsOpen (out.raw : Set Point) x then
              1 / ((sc.side : ℝ) * compensator sc q out x) else 0
        then (1 : ℝ) else 0 := fun _ _ => by split_ifs <;> norm_num
    by_cases h : active q out ∧ ∃ j ∈ checks q, threshold ≤ ∑ x ∈ B q j,
        if OpenFlipWitness.IsOpen (out.raw : Set Point) x then
          1 / ((sc.side : ℝ) * compensator sc q out x) else 0
    · rw [ite_eq_left h]
      obtain ⟨hact, j, hj, hth⟩ := h
      have h1 : (1 : ℝ) = if active q out ∧ threshold ≤ ∑ x ∈ B q j,
          if OpenFlipWitness.IsOpen (out.raw : Set Point) x then
            1 / ((sc.side : ℝ) * compensator sc q out x) else 0
          then (1 : ℝ) else 0 := (ite_eq_left ⟨hact, hth⟩).symm
      exact h1.trans_le (Finset.single_le_sum hnn hj)
    · rw [ite_eq_right h]
      exact Finset.sum_nonneg hnn
  have hle := expectationFrom_le_of_le sc _ _ q 0 initial (fun r _ _ => hinc r)
    (fun r _ _ v => hshort_nn r v) (fun _ => zero_le_one) hpoint
  rw [expectationFrom_sum] at hle
  exact hle.trans (Finset.sum_le_sum fun j hj => hcheck q hqR j hj)

/-- The line size, multiplicity cap and overlap budget give the inverse power
used in Proposition 4.3. `k` can be any integer at least `136 / η`. -/
theorem g2_moment_budget_le {n η C0 E : ℝ} (k b : ℕ)
    (hn : 1 ≤ n) (hη : 0 < η) (hC0 : 0 < C0)
    (hb : (b : ℝ) ≤ 2 * n ^ (1 - η / 4)) (hk : 17 ≤ (k : ℝ) * η / 8) :
    (k : ℝ) ^ k * (max (C0 / n * b) (2 * n ^ (-(9 * η / 10)))) ^ k * Real.exp E /
        (n ^ (-η / 8)) ^ k ≤
      ((k : ℝ) * (2 * max C0 1)) ^ k * Real.exp E * n ^ (-17 : ℝ) := by
  have hn0 : 0 < n := zero_lt_one.trans_le hn
  let C := 2 * max C0 1
  have hC0le : 2 * C0 ≤ C := mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
  have hCle : 2 ≤ C := by dsimp [C]; nlinarith [le_max_right C0 (1 : ℝ)]
  have hm : max (C0 / n * b) (2 * n ^ (-(9 * η / 10))) ≤ C * n ^ (-η / 4) := by
    apply max_le
    · calc
        C0 / n * b ≤ C0 / n * (2 * n ^ (1 - η / 4)) :=
          mul_le_mul_of_nonneg_left hb (div_nonneg hC0.le hn0.le)
        _ = (2 * C0) * n ^ (-η / 4) := by
          rw [show 1 - η / 4 = 1 + (-η / 4) by ring, Real.rpow_add hn0, Real.rpow_one]
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hC0le (Real.rpow_nonneg hn0.le _)
    · calc
        2 * n ^ (-(9 * η / 10)) ≤ 2 * n ^ (-η / 4) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn (by linarith)) (by norm_num)
        _ ≤ _ := mul_le_mul_of_nonneg_right hCle (Real.rpow_nonneg hn0.le _)
  have hmax0 : 0 ≤ max (C0 / n * b) (2 * n ^ (-(9 * η / 10))) :=
    le_max_of_le_right (by positivity)
  have hthreshold : 0 < n ^ (-η / 8) := Real.rpow_pos_of_pos hn0 _
  calc
    _ ≤ (k : ℝ) ^ k * (C * n ^ (-η / 4)) ^ k * Real.exp E / (n ^ (-η / 8)) ^ k := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hmax0 hm k) (by positivity))
          (Real.exp_pos E).le) (pow_nonneg hthreshold.le k)
    _ = ((k : ℝ) * C) ^ k * Real.exp E * n ^ ((-η / 8) * k) := by
      have hratio : n ^ (-η / 4) / n ^ (-η / 8) = n ^ (-η / 8) := by
        rw [← Real.rpow_sub hn0]
        congr 1
        ring
      conv_rhs => rw [Real.rpow_mul_natCast hn0.le, ← hratio, div_pow]
      rw [mul_pow (k : ℝ), mul_pow C]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn (by linarith))
      (by dsimp [C]; positivity)

/-- The total test count may grow as the eighth power of the side length
while retaining an inverse ninth-power first-failure estimate. -/
theorem g2_sum_budget_le {J : Type*} (checks : ℕ → Finset J) (R : ℕ)
    (failure : ℕ → J → ℝ) {n C : ℝ} (hn : 0 < n) (hC : 0 ≤ C)
    (hcount : (∑ q ∈ Finset.range R, ((checks q).card : ℝ)) ≤ n ^ (8 : ℝ))
    (hfail : ∀ q < R, ∀ j ∈ checks q, failure q j ≤ C * n ^ (-17 : ℝ)) :
    (∑ q ∈ Finset.range R, ∑ j ∈ checks q, failure q j) ≤ C * n ^ (-9 : ℝ) := by
  calc
    _ ≤ ∑ q ∈ Finset.range R, ∑ _j ∈ checks q, C * n ^ (-17 : ℝ) :=
      Finset.sum_le_sum fun q hq => Finset.sum_le_sum (hfail q (Finset.mem_range.mp hq))
    _ = (∑ q ∈ Finset.range R, ((checks q).card : ℝ)) * (C * n ^ (-17 : ℝ)) := by
      simp_rw [Finset.sum_const, nsmul_eq_mul]
      rw [Finset.sum_mul]
    _ ≤ n ^ (8 : ℝ) * (C * n ^ (-17 : ℝ)) :=
      mul_le_mul_of_nonneg_right hcount (mul_nonneg hC (Real.rpow_nonneg hn.le _))
    _ = _ := by
      rw [mul_left_comm, ← Real.rpow_add hn]
      norm_num

end G2Closure

section ConflictDeletionClosure

/-- Step bound on Type A + Type B expected new conflicts from per-candidate sums. -/
theorem step_conflicts_le_of_bounds (sc : Schedule) (t : ℕ) (s : State)
    (hinc : 0 ≤ sc.increment t) (hshort : ∀ v, 0 ≤ sc.shortSurvival t v)
    (hlong : ∀ v, 0 ≤ s.longSurvival v)
    (harr : ∀ u ∈ s.raw, s.arrival u ≤ t)
    {δA δB Wbound : ℝ}
    (hδA : 0 ≤ δA) (hδB : 0 ≤ δB)
    (hA : ∀ w ∈ candidates sc t s,
      (∑ z ∈ (candidates sc t s).filter (fun z =>
          w ≠ z ∧ ∃ y ∈ s.raw, w ≠ y ∧ y ≠ z ∧ det w y z = 0),
        sampling sc t s z) ≤ δA)
    (hB : ∀ w ∈ candidates sc t s,
      (∑ z1 ∈ (candidates sc t s).filter (fun z1 => w ≠ z1),
        ∑ z2 ∈ (candidates sc t s).filter (fun z2 => z1 ≠ z2 ∧ z2 ≠ w ∧ det w z1 z2 = 0),
          sampling sc t s z1 * sampling sc t s z2) ≤ δB)
    (hW : (∑ w ∈ candidates sc t s, sampling sc t s w) ≤ Wbound) :
    (∑ bits : sc.grid → Bool, roundLaw sc t s bits *
        (((transition sc t s bits).raw \ retained (transition sc t s bits)).card : ℝ)) ≤
      ((s.raw \ retained s).card : ℝ) + (δA + δB) * Wbound := by
  have hexp := expected_new_conflicts_le sc t s hinc hshort hlong harr
  have hp_nn : ∀ w, 0 ≤ sampling sc t s w :=
    fun w => sampling_nonneg sc t s w hinc (hshort w) (hlong w)
  have hA_sum :
      (∑ w ∈ candidates sc t s, ∑ z ∈ (candidates sc t s).filter (fun z =>
          w ≠ z ∧ ∃ y ∈ s.raw, w ≠ y ∧ y ≠ z ∧ det w y z = 0),
        sampling sc t s w * sampling sc t s z) ≤
      δA * ∑ w ∈ candidates sc t s, sampling sc t s w := by
    calc
      _ = ∑ w ∈ candidates sc t s, sampling sc t s w *
            ∑ z ∈ (candidates sc t s).filter (fun z =>
              w ≠ z ∧ ∃ y ∈ s.raw, w ≠ y ∧ y ≠ z ∧ det w y z = 0),
            sampling sc t s z := by
          refine Finset.sum_congr rfl fun w _ => by rw [Finset.mul_sum]
      _ ≤ ∑ w ∈ candidates sc t s, sampling sc t s w * δA :=
          Finset.sum_le_sum fun w hw => mul_le_mul_of_nonneg_left (hA w hw) (hp_nn w)
      _ = δA * ∑ w ∈ candidates sc t s, sampling sc t s w := by
          rw [← Finset.sum_mul, mul_comm]
  have hB_sum :
      (∑ w ∈ candidates sc t s, ∑ z1 ∈ (candidates sc t s).filter (fun z1 => w ≠ z1),
        ∑ z2 ∈ (candidates sc t s).filter (fun z2 => z1 ≠ z2 ∧ z2 ≠ w ∧ det w z1 z2 = 0),
          sampling sc t s w * sampling sc t s z1 * sampling sc t s z2) ≤
      δB * ∑ w ∈ candidates sc t s, sampling sc t s w := by
    calc
      _ = ∑ w ∈ candidates sc t s, sampling sc t s w *
            ∑ z1 ∈ (candidates sc t s).filter (fun z1 => w ≠ z1),
              ∑ z2 ∈ (candidates sc t s).filter (fun z2 => z1 ≠ z2 ∧ z2 ≠ w ∧ det w z1 z2 = 0),
                sampling sc t s z1 * sampling sc t s z2 := by
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z1 _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z2 _ => by ring
      _ ≤ ∑ w ∈ candidates sc t s, sampling sc t s w * δB :=
          Finset.sum_le_sum fun w hw => mul_le_mul_of_nonneg_left (hB w hw) (hp_nn w)
      _ = δB * ∑ w ∈ candidates sc t s, sampling sc t s w := by
          rw [← Finset.sum_mul, mul_comm]
  have hAB_nn : 0 ≤ δA + δB := add_nonneg hδA hδB
  calc
    (∑ bits : sc.grid → Bool, roundLaw sc t s bits *
        (((transition sc t s bits).raw \ retained (transition sc t s bits)).card : ℝ))
        ≤ ((s.raw \ retained s).card : ℝ) +
            δA * (∑ w ∈ candidates sc t s, sampling sc t s w) +
            δB * (∑ w ∈ candidates sc t s, sampling sc t s w) := by linarith
    _ = ((s.raw \ retained s).card : ℝ) + (δA + δB) * ∑ w ∈ candidates sc t s, sampling sc t s w := by ring
    _ ≤ ((s.raw \ retained s).card : ℝ) + (δA + δB) * Wbound :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hW hAB_nn)

/-- Accumulate expected conflict deletions across rounds `0 .. R` on a downward-hereditary good event. -/
theorem accumulated_deleted_expectation_le (sc : Schedule) (good : ℕ → State → Prop)
    (hinc : ∀ t, 0 ≤ sc.increment t) (hshort : ∀ t v, 0 ≤ sc.shortSurvival t v)
    (hmono : ∀ t s bits, good (t + 1) (transition sc t s bits) → good t s)
    (stepCap : ℕ → ℝ) (hcap_nn : ∀ t, 0 ≤ stepCap t) (R : ℕ)
    (hstep : ∀ t < R, ∀ s, Reachable sc t 0 initial s → good t s →
      (∑ bits : sc.grid → Bool, roundLaw sc t s bits *
          (((transition sc t s bits).raw \ retained (transition sc t s bits)).card : ℝ)) ≤
        ((s.raw \ retained s).card : ℝ) + stepCap t) :
    expectationFrom sc (fun out =>
        if good R out then ((out.raw \ retained out).card : ℝ) else 0) R 0 initial ≤
      ∑ t ∈ Finset.range R, stepCap t := by
  induction R with
  | zero =>
    simp [expectationFrom, initial]
  | succ R ih =>
    have hsplit :
        expectationFrom sc (fun out =>
            if good (R + 1) out then ((out.raw \ retained out).card : ℝ) else 0)
          (R + 1) 0 initial =
        expectationFrom sc (fun s =>
            ∑ bits : sc.grid → Bool, roundLaw sc R s bits *
              (if good (R + 1) (transition sc R s bits) then
                (((transition sc R s bits).raw \ retained (transition sc R s bits)).card : ℝ) else 0))
          R 0 initial := by
      have hcomp : ∀ k t s,
          expectationFrom sc (fun out =>
              if good (t + k + 1) out then ((out.raw \ retained out).card : ℝ) else 0)
            (k + 1) t s =
          expectationFrom sc (fun u =>
              ∑ bits : sc.grid → Bool, roundLaw sc (t + k) u bits *
                (if good (t + k + 1) (transition sc (t + k) u bits) then
                  (((transition sc (t + k) u bits).raw \ retained (transition sc (t + k) u bits)).card : ℝ) else 0))
            k t s := by
        intro k
        induction k with
        | zero =>
          intro t s
          simp [expectationFrom]
        | succ k ihk =>
          intro t s
          change ∑ bits : sc.grid → Bool, roundLaw sc t s bits *
              expectationFrom sc (fun out =>
                if good (t + (k + 1) + 1) out then ((out.raw \ retained out).card : ℝ) else 0)
              (k + 1) (t + 1) (transition sc t s bits) =
            ∑ bits : sc.grid → Bool, roundLaw sc t s bits *
              expectationFrom sc (fun u =>
                ∑ b : sc.grid → Bool, roundLaw sc (t + (k + 1)) u b *
                  (if good (t + (k + 1) + 1) (transition sc (t + (k + 1)) u b) then
                    (((transition sc (t + (k + 1)) u b).raw \ retained (transition sc (t + (k + 1)) u b)).card : ℝ) else 0))
              k (t + 1) (transition sc t s bits)
          refine Finset.sum_congr rfl fun bits _ => ?_
          congr 1
          have hidx1 : t + (k + 1) + 1 = (t + 1) + k + 1 := by omega
          have hidx2 : t + (k + 1) = (t + 1) + k := by omega
          simp_rw [hidx1, hidx2]
          exact ihk (t + 1) (transition sc t s bits)
      simpa using hcomp R 0 initial
    rw [hsplit]
    have hstep_expect :
        expectationFrom sc (fun s =>
            ∑ bits : sc.grid → Bool, roundLaw sc R s bits *
              (if good (R + 1) (transition sc R s bits) then
                (((transition sc R s bits).raw \ retained (transition sc R s bits)).card : ℝ) else 0))
          R 0 initial ≤
        expectationFrom sc (fun s =>
            if good R s then ((s.raw \ retained s).card : ℝ) + stepCap R else 0)
          R 0 initial := by
      refine expectationFrom_le_of_reachable sc _ _ R 0 initial (fun r _ _ => hinc r)
        (fun r _ _ v => hshort r v) (fun _ => zero_le_one) ?_
      intro s hreach
      have hlong_s := reachable_longSurvival_nonneg sc R 0 initial s hreach (fun _ => zero_le_one)
      by_cases hg : good R s
      · rw [ite_eq_left hg]
        calc
          (∑ bits : sc.grid → Bool, roundLaw sc R s bits *
              (if good (R + 1) (transition sc R s bits) then
                (((transition sc R s bits).raw \ retained (transition sc R s bits)).card : ℝ) else 0))
              ≤ ∑ bits : sc.grid → Bool, roundLaw sc R s bits *
                  (((transition sc R s bits).raw \ retained (transition sc R s bits)).card : ℝ) := by
                refine Finset.sum_le_sum fun bits _ => ?_
                refine mul_le_mul_of_nonneg_left ?_ (roundLaw_nonneg sc R s bits (hinc R) (hshort R) hlong_s)
                split_ifs
                · exact le_rfl
                · exact Nat.cast_nonneg _
          _ ≤ ((s.raw \ retained s).card : ℝ) + stepCap R := hstep R (Nat.lt_succ_self R) s hreach hg
      · have hzero : ∀ bits : sc.grid → Bool,
            (if good (R + 1) (transition sc R s bits) then
              (((transition sc R s bits).raw \ retained (transition sc R s bits)).card : ℝ) else 0) = 0 := by
          intro bits
          have hng : ¬ good (R + 1) (transition sc R s bits) := fun h' => hg (hmono R s bits h')
          simp [hng]
        simp [hg, hzero]
    refine hstep_expect.trans ?_
    have hrewrite :
        (fun s => if good R s then ((s.raw \ retained s).card : ℝ) + stepCap R else 0) =
          (fun s => (if good R s then ((s.raw \ retained s).card : ℝ) else 0) +
            (if good R s then stepCap R else 0)) := by
      funext s
      split_ifs <;> ring
    rw [hrewrite, expectationFrom_add]
    have hconst_le :
        expectationFrom sc (fun s => if good R s then stepCap R else 0) R 0 initial ≤ stepCap R := by
      have hle1 := expectationFrom_le_of_le sc (fun s => if good R s then stepCap R else 0)
        (fun _ => stepCap R) R 0 initial (fun r _ _ => hinc r)
        (fun r _ _ v => hshort r v) (fun _ => zero_le_one)
        (fun s => by by_cases hg : good R s <;> simp [hg, hcap_nn R])
      refine hle1.trans_eq ?_
      rw [show (fun _ : State => stepCap R) = (fun _ : State => stepCap R * (1 : ℝ)) by funext _; ring,
        expectationFrom_const_mul, expectationFrom_one, mul_one]
    rw [Finset.sum_range_succ]
    exact add_le_add (ih fun t ht => hstep t (Nat.lt_succ_of_lt ht)) hconst_le

/-- Every Type A conflict partner `z` of a candidate `w` has exactly one raw witness
on `L(w, z)`, placing `z` inside the active neighborhood of `w`. -/
theorem typeA_partner_witness_card_eq_one (sc : Schedule) (t : ℕ) (s : State)
    {w z : Point} (hw : w ∈ candidates sc t s)
    (hz : z ∈ (candidates sc t s).filter (fun z =>
      w ≠ z ∧ ∃ y ∈ s.raw, w ≠ y ∧ y ≠ z ∧ det w y z = 0)) :
    (witnesses s w z).card = 1 := by
  obtain ⟨_, hwz, y, hyRaw, hwy, hyz, hdet⟩ := Finset.mem_filter.mp hz
  have hwOpen := ((mem_candidates_iff sc t s w).mp hw).2.2
  have hyWit : y ∈ witnesses s w z := by
    refine Finset.mem_filter.mpr ⟨hyRaw, hwy.symm, ?_⟩
    unfold det at hdet ⊢
    linear_combination -hdet
  have hle : (witnesses s w z).card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro u hu v hv
    rcases Finset.mem_filter.mp hu with ⟨huRaw, huNe, huDet⟩
    rcases Finset.mem_filter.mp hv with ⟨hvRaw, hvNe, hvDet⟩
    by_contra huv
    have hduv : det w u v = 0 := by
      by_contra hne
      have hz1 : det w u z = 0 := by
        unfold det at huDet ⊢
        linear_combination -huDet
      have hz2 : det w v z = 0 := by
        unfold det at hvDet ⊢
        linear_combination -hvDet
      exact hwz (eq_center_of_det_eq_zero hne hz1 hz2).symm
    exact hwOpen.2 u huRaw v hvRaw huv hduv
  have hge : 1 ≤ (witnesses s w z).card := Finset.one_le_card.mpr ⟨y, hyWit⟩
  omega

/-- The weighted, current-round active neighborhood through `w`. -/
noncomputable def candidateActiveWeight (sc : Schedule) (t : ℕ) (s : State) (w : Point) : ℝ :=
  ∑ z ∈ (candidates sc t s).filter (fun z => z ≠ w ∧ (witnesses s w z).card = 1),
    1 / ((sc.side : ℝ) * compensator sc t s z)

/-- The strictly off-diagonal weighted codegree over the current candidate set. -/
noncomputable def candidateCodegreeWeight (sc : Schedule) (t : ℕ) (s : State) (w : Point) : ℝ :=
  ∑ z1 ∈ (candidates sc t s).filter (fun z1 => w ≠ z1),
    ∑ z2 ∈ (candidates sc t s).filter (fun z2 => z1 ≠ z2 ∧ z2 ≠ w ∧ det w z1 z2 = 0),
      (1 / ((sc.side : ℝ) * compensator sc t s z1)) *
        (1 / ((sc.side : ℝ) * compensator sc t s z2))

/-- The §4.6 bounds for a step of the actual capped Bernoulli law. The three
inputs are the active neighborhood, the ordered weighted codegree, and the
unweighted inverse-survival sum in the current rectangle. -/
theorem step_conflicts_le_of_weighted_caps (sc : Schedule) (t : ℕ) (s : State)
    (hinc : 0 ≤ sc.increment t) (hshort : ∀ v, 0 ≤ sc.shortSurvival t v)
    (hlong : ∀ v, 0 ≤ s.longSurvival v) (harr : ∀ u ∈ s.raw, s.arrival u ≤ t)
    {D Q N : ℝ} (hD0 : 0 ≤ D) (hQ0 : 0 ≤ Q)
    (hD : ∀ w ∈ candidates sc t s, candidateActiveWeight sc t s w ≤ D)
    (hQ : ∀ w ∈ candidates sc t s, candidateCodegreeWeight sc t s w ≤ Q)
    (hN : hittingWeight sc t s (sc.rectangle t) ≤ N) :
    (∑ bits : sc.grid → Bool, roundLaw sc t s bits *
        (((transition sc t s bits).raw \ retained (transition sc t s bits)).card : ℝ)) ≤
      ((s.raw \ retained s).card : ℝ) +
        (sc.increment t * D + sc.increment t ^ 2 * Q) * (sc.increment t * N) := by
  let f (v : Point) := 1 / ((sc.side : ℝ) * compensator sc t s v)
  have hf0 : ∀ v, 0 ≤ f v := fun v =>
    div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hshort v) (hlong v)))
  have hp0 : ∀ v, 0 ≤ sampling sc t s v := fun v =>
    sampling_nonneg sc t s v hinc (hshort v) (hlong v)
  have hp : ∀ v ∈ candidates sc t s, sampling sc t s v ≤ sc.increment t * f v := by
    intro v hv
    simp [sampling, hv, f, div_eq_mul_inv]
  have hrect : candidates sc t s ⊆ sc.rectangle t := fun v hv =>
    ((mem_candidates_iff sc t s v).mp hv).2.1
  refine step_conflicts_le_of_bounds sc t s hinc hshort hlong harr
    (mul_nonneg hinc hD0) (mul_nonneg (sq_nonneg _) hQ0) ?_ ?_ ?_
  · intro w hw
    let partners := (candidates sc t s).filter (fun z =>
      w ≠ z ∧ ∃ y ∈ s.raw, w ≠ y ∧ y ≠ z ∧ det w y z = 0)
    have hsub : partners ⊆ (candidates sc t s).filter
        (fun z => z ≠ w ∧ (witnesses s w z).card = 1) := by
      intro z hz
      have hspec := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨hspec.1, hspec.2.1.symm,
        typeA_partner_witness_card_eq_one sc t s hw hz⟩
    calc
      ∑ z ∈ partners, sampling sc t s z ≤ ∑ z ∈ partners, sc.increment t * f z :=
        Finset.sum_le_sum fun z hz => hp z (Finset.mem_filter.mp hz).1
      _ = sc.increment t * ∑ z ∈ partners, f z := (Finset.mul_sum ..).symm
      _ ≤ sc.increment t * candidateActiveWeight sc t s w :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub
          fun z _ _ => hf0 z) hinc
      _ ≤ _ := mul_le_mul_of_nonneg_left (hD w hw) hinc
  · intro w hw
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hQ w hw) (sq_nonneg _))
    unfold candidateCodegreeWeight
    simp_rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z1 hz1 => Finset.sum_le_sum fun z2 hz2 => ?_
    calc
      sampling sc t s z1 * sampling sc t s z2 ≤
          (sc.increment t * f z1) * (sc.increment t * f z2) :=
        mul_le_mul (hp z1 (Finset.mem_filter.mp hz1).1) (hp z2 (Finset.mem_filter.mp hz2).1)
          (hp0 z2) (mul_nonneg hinc (hf0 z1))
      _ = _ := by dsimp [f]; ring
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hN hinc)
    have hset : eligible sc t s (sc.rectangle t) = candidates sc t s := Finset.inter_eq_left.mpr hrect
    rw [hittingWeight, hset, Finset.mul_sum]
    exact Finset.sum_le_sum hp

/-- Accumulate the §4.6 deletion estimate on a surviving history. When `d`
is the step bound, `M` bounds the two neighborhood weights together and `B`
bounds the total schedule mass, the loss is at most `2 B M d n`. -/
theorem accumulated_deleted_expectation_le_of_weighted_caps (sc : Schedule)
    (good : ℕ → State → Prop) (R : ℕ) {d M B : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hM0 : 0 ≤ M) (hinc : ∀ t, 0 ≤ sc.increment t)
    (hshort : ∀ t v, 0 ≤ sc.shortSurvival t v)
    (hmono : ∀ t s bits, good (t + 1) (transition sc t s bits) → good t s)
    (hstep : ∀ t < R, sc.increment t ≤ d)
    (hmass : (∑ t ∈ Finset.range R, sc.increment t) ≤ B)
    (hweights : ∀ t < R, ∀ s, Reachable sc t 0 initial s → good t s →
      ∃ D Q : ℝ, 0 ≤ D ∧ 0 ≤ Q ∧ D + Q ≤ M ∧
        (∀ w ∈ candidates sc t s, candidateActiveWeight sc t s w ≤ D) ∧
        (∀ w ∈ candidates sc t s, candidateCodegreeWeight sc t s w ≤ Q) ∧
        hittingWeight sc t s (sc.rectangle t) ≤ 2 * (sc.side : ℝ)) :
    expectationFrom sc (fun out =>
        if good R out then ((out.raw \ retained out).card : ℝ) else 0) R 0 initial ≤
      (2 * B * M * d) * (sc.side : ℝ) := by
  let W := d * M * (2 * (sc.side : ℝ))
  have hW0 : 0 ≤ W := by dsimp [W]; positivity
  have hacc := accumulated_deleted_expectation_le sc good hinc hshort hmono
    (fun t => W * sc.increment t) (fun t => mul_nonneg hW0 (hinc t)) R ?_
  · refine hacc.trans ?_
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left hmass hW0).trans_eq (by dsimp [W]; ring)
  · intro t ht s hreach hgood
    obtain ⟨D, Q, hD0, hQ0, hDQ, hD, hQ, hN⟩ := hweights t ht s hreach hgood
    have hlong := reachable_longSurvival_nonneg sc t 0 initial s hreach (fun _ => zero_le_one)
    have hinit : ∀ u ∈ initial.raw, 1 ≤ initial.arrival u ∧ initial.arrival u ≤ 0 := by
      simp [initial]
    have harr : ∀ u ∈ s.raw, s.arrival u ≤ t := fun u hu => by
      simpa using (reachable_arrival_bounds sc t 0 initial s hreach hinit u hu).2
    refine (step_conflicts_le_of_weighted_caps sc t s (hinc t) (hshort t) hlong harr
      hD0 hQ0 hD hQ hN).trans (add_le_add le_rfl ?_)
    have hDQ' : sc.increment t * D + sc.increment t ^ 2 * Q ≤ d * M := by
      calc
        _ ≤ sc.increment t * D + sc.increment t * Q := by
          apply add_le_add le_rfl
          exact mul_le_mul_of_nonneg_right
            (show sc.increment t ^ 2 ≤ sc.increment t by
              simpa [pow_two] using mul_le_mul_of_nonneg_left ((hstep t ht).trans hd1) (hinc t)) hQ0
        _ = sc.increment t * (D + Q) := by ring
        _ ≤ _ := mul_le_mul (hstep t ht) hDQ (add_nonneg hD0 hQ0) hd0
    calc
      _ ≤ d * M * (sc.increment t * (2 * (sc.side : ℝ))) :=
        mul_le_mul_of_nonneg_right hDQ'
          (mul_nonneg (hinc t) (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))
      _ = W * sc.increment t := by dsimp [W]; ring

/-- The normalized §4.6 deletion error from the step and neighborhood bounds
vanishes for fixed schedule mass and logarithmic neighborhood constants. -/
theorem deletion_error_tendsto_zero {η B C : ℝ} (hη : 0 < η) :
    Filter.Tendsto (fun n : ℕ => (2 * B * C) * ((n : ℝ) ^ (-η / 5) * Real.log n))
      Filter.atTop (𝓝 0) := by
  have hreal := (isLittleO_log_rpow_atTop (r := η / 5) (by positivity)).tendsto_div_nhds_zero
  have hnat := hreal.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hmul := hnat.const_mul (2 * B * C)
  rw [mul_zero] at hmul
  convert hmul using 1
  funext n
  change (2 * B * C) * ((n : ℝ) ^ (-η / 5) * Real.log n) =
    (2 * B * C) * (Real.log n / (n : ℝ) ^ (η / 5))
  rw [show -η / 5 = -(η / 5) by ring, Real.rpow_neg (Nat.cast_nonneg _)]
  ring

end ConflictDeletionClosure

end NibbleClosuresG2Conflict

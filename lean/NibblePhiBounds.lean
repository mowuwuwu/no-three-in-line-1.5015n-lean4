import NibbleHarmonicStep
import DiscreteRadonBridge
import SubPoissonDominance
import PrimitiveLineHitting

open GridLineSupports RawNibbleProcess RawNibbleOverlap
open Bench.Tier1ODE NoThreeInLine.HarmonicLine
open NibbleClockWeights NibbleOverlapFactors NibbleHarmonicStep
open DiscreteRadonBridge SubPoissonDominance
open PrimitiveLineDivisors PrimitiveLineHarmonic PrimitiveLineHitting RadonTotalVariation
open scoped BigOperators

namespace NibblePhiBounds

section ClockAndPsiBounds

theorem psi_le_one {u : ℝ} (_hu : 0 ≤ u) : psi u ≤ 1 := by
  unfold psi
  have hexp : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have hmul : (1 + u) * Real.exp (-u) ≤ Real.exp u * Real.exp (-u) :=
    mul_le_mul_of_nonneg_right hexp (Real.exp_nonneg (-u))
  calc
    (1 + u) * Real.exp (-u) ≤ Real.exp u * Real.exp (-u) := hmul
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

theorem clock_le_two_log_inv {m c : ℝ} (h0 : 0 ≤ m) (hc0 : 0 < c) (_hc1 : c ≤ 1)
    (hgap : m ≤ 2 - 2 * c) :
    clock m ≤ 2 * Real.log c⁻¹ := by
  let u := clock m
  have hu : 0 ≤ u := clock_nonneg m
  have hlt2 : m < 2 := by linarith
  have hmu : mu u = m := clock_equation m h0 hlt2
  have hexp_half : 1 + u / 2 ≤ Real.exp (u / 2) := by linarith [Real.add_one_le_exp (u / 2)]
  have h2u : 2 + u ≤ 2 * Real.exp (u / 2) := by linarith
  have hdiff : 2 * c ≤ (2 + u) * Real.exp (-u) := by
    have : 2 - mu u = (2 + u) * Real.exp (-u) := by unfold mu; ring
    linarith [hmu]
  have hbound : (2 + u) * Real.exp (-u) ≤ 2 * Real.exp (-(u / 2)) := by
    calc
      (2 + u) * Real.exp (-u)
          ≤ (2 * Real.exp (u / 2)) * Real.exp (-u) :=
            mul_le_mul_of_nonneg_right h2u (Real.exp_nonneg (-u))
      _ = 2 * (Real.exp (u / 2) * Real.exp (-u)) := by ring
      _ = 2 * Real.exp (-(u / 2)) := by
            rw [← Real.exp_add, show u / 2 + -u = -(u / 2) by ring]
  have hcexp : c ≤ Real.exp (-(u / 2)) := by linarith
  have hlog : Real.log c ≤ -(u / 2) := (Real.log_le_iff_le_exp hc0).mpr hcexp
  rw [Real.log_inv]
  linarith

theorem clock_le_of_gap {m c U : ℝ} (h0 : 0 ≤ m) (hc0 : 0 < c) (_hc1 : c ≤ 1)
    (hgap : m ≤ 2 - 2 * c) (hU : 2 * Real.log c⁻¹ ≤ U) :
    clock m ≤ U :=
  (clock_le_two_log_inv h0 hc0 _hc1 hgap).trans hU

theorem shortWeight_le_one (plan : Plan) (t : ℕ) (v : Point) :
    shortWeight plan t v ≤ 1 := by
  unfold shortWeight
  calc
    ∏ d ∈ shortDirections plan.cutoff, psi (clock (load plan v d t))
        ≤ ∏ _d ∈ shortDirections plan.cutoff, (1 : ℝ) :=
          Finset.prod_le_prod₀ (fun d _ => (psi_pos (clock_nonneg _)).le)
            fun d _ => psi_le_one (clock_nonneg _)
    _ = 1 := Finset.prod_const_one

theorem shortWeight_ge_pow_gap (plan : Plan) (t : ℕ) (v : Point) {c : ℝ}
    (hc : 0 < c) (hinc : ∀ j < t, 0 ≤ plan.increment j)
    (hgap : ∀ d ∈ shortDirections plan.cutoff, load plan v d t ≤ 2 - 2 * c) :
    c ^ (shortDirections plan.cutoff).card ≤ shortWeight plan t v := by
  unfold shortWeight
  have hstep : ∀ d ∈ shortDirections plan.cutoff, c ≤ psi (clock (load plan v d t)) := by
    intro d hd
    have hgapd := hgap d hd
    have hclock := clock_equation (load plan v d t) (load_nonneg plan v d t hinc) (by linarith)
    have hge := psi_ge_half_gap (clock_nonneg (load plan v d t))
    rw [hclock] at hge
    linarith
  calc c ^ (shortDirections plan.cutoff).card
      = ∏ _d ∈ shortDirections plan.cutoff, c := by rw [Finset.prod_const]
    _ ≤ ∏ d ∈ shortDirections plan.cutoff, psi (clock (load plan v d t)) :=
      Finset.prod_le_prod₀ (fun _ _ => hc.le) fun d hd => hstep d hd

theorem shortDirections_card_le (A : ℕ) :
    (shortDirections A).card ≤ (2 * A + 1) ^ 2 := by
  unfold shortDirections
  refine (Finset.card_filter_le _ _).trans ?_
  have hprod : ((Finset.Icc (-(A : ℤ)) A).product (Finset.Icc (-(A : ℤ)) A)).card =
      (2 * A + 1) ^ 2 := by
    rw [Finset.product_eq_sprod, Finset.card_product, Int.card_Icc]
    have hlen : ((A : ℤ) + 1 - -(A : ℤ)).toNat = 2 * A + 1 := by omega
    rw [hlen, pow_two]
  rw [hprod]

end ClockAndPsiBounds

section HarmonicAndPhiBounds

noncomputable def shortLineHarmonic (plan : Plan) (q horizon : ℕ) (v d : Point) (s : ℕ) : ℝ :=
  harmonic s (clock (load plan v d q)) (clock (load plan v d horizon))

noncomputable def phiProduct (plan : Plan) (q horizon : ℕ) (v : Point) (hitCount : Point → ℕ) : ℝ :=
  ∏ d ∈ shortDirections plan.cutoff, shortLineHarmonic plan q horizon v d (hitCount d)

theorem harmonic_zero_ge_one {u uStar : ℝ} (hu : 0 ≤ u) (huv : u ≤ uStar) :
    1 ≤ harmonic 0 u uStar := by
  rw [harmonic_zero u uStar (hu.trans huv)]
  rw [le_div_iff₀ (by linarith : (0 : ℝ) < 1 + uStar)]
  nlinarith [sq_nonneg (uStar - u), mul_nonneg hu (sub_nonneg.mpr huv)]

theorem harmonic_zero_le_one_add {u uStar : ℝ} (hu : 0 ≤ u) (huv : u ≤ uStar) :
    harmonic 0 u uStar ≤ 1 + uStar := by
  rw [harmonic_zero u uStar (hu.trans huv)]
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 + uStar)]
  nlinarith [mul_nonneg hu (sub_nonneg.mpr huv), sq_nonneg (uStar - u)]

theorem harmonic_one_le_one {u uStar : ℝ} (hu : 0 ≤ u) (huv : u ≤ uStar) :
    harmonic 1 u uStar ≤ 1 := by
  rw [harmonic_one u uStar (hu.trans huv)]
  rw [div_le_one (by linarith : (0 : ℝ) < 1 + uStar)]
  linarith

theorem inv_one_add_le_harmonic_one {u uStar U : ℝ} (hu : 0 ≤ u) (huv : u ≤ uStar)
    (hU : uStar ≤ U) :
    (1 + U)⁻¹ ≤ harmonic 1 u uStar := by
  rw [harmonic_one u uStar (hu.trans huv)]
  rw [inv_eq_one_div, div_le_div_iff₀ (by linarith : (0 : ℝ) < 1 + U) (by linarith : (0 : ℝ) < 1 + uStar)]
  nlinarith

theorem harmonic_bounds {s : ℕ} (hs : s < 2) {u uStar U : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ uStar) (hU : uStar ≤ U) :
    (1 + U)⁻¹ ≤ harmonic s u uStar ∧ harmonic s u uStar ≤ 1 + U := by
  have hU0 : 0 ≤ U := (hu.trans huv).trans hU
  have hU' : 1 ≤ 1 + U := by linarith
  have hInv : (1 + U)⁻¹ ≤ 1 := by
    rw [inv_le_one_iff₀]
    exact Or.inr hU'
  interval_cases s
  · exact ⟨hInv.trans (harmonic_zero_ge_one hu huv),
      (harmonic_zero_le_one_add hu huv).trans (by linarith)⟩
  · exact ⟨inv_one_add_le_harmonic_one hu huv hU,
      (harmonic_one_le_one hu huv).trans hU'⟩

theorem harmonic_self {s : ℕ} (hs : s < 2) {u : ℝ} (hu : 0 ≤ u) :
    harmonic s u u = 1 := by
  have hpos : 0 < psi u := psi_pos hu
  have hexp : Real.exp (-(u - u)) = 1 := by rw [sub_self, neg_zero, Real.exp_zero]
  interval_cases s
  · unfold NoThreeInLine.HarmonicLine.harmonic survival
    rw [hexp]
    field_simp
    ring
  · unfold NoThreeInLine.HarmonicLine.harmonic survival
    rw [hexp]
    field_simp

theorem phiProduct_initial (plan : Plan) (horizon : ℕ) (v : Point) :
    phiProduct plan 0 horizon v (fun _ => 0) = 1 := by
  unfold phiProduct shortLineHarmonic
  refine Finset.prod_eq_one fun d _ => ?_
  have h0 : load plan v d 0 = 0 := by simp [load]
  rw [h0, clock_zero]
  have huStar : 0 ≤ clock (load plan v d horizon) := clock_nonneg _
  rw [harmonic_zero 0 (clock (load plan v d horizon)) huStar]
  have hden : (1 + clock (load plan v d horizon)) ≠ 0 := by linarith
  field_simp [hden]
  ring

theorem phiProduct_horizon (plan : Plan) (horizon : ℕ) (v : Point) (hitCount : Point → ℕ)
    (hs : ∀ d ∈ shortDirections plan.cutoff, hitCount d < 2) :
    phiProduct plan horizon horizon v hitCount = 1 := by
  unfold phiProduct shortLineHarmonic
  apply Finset.prod_eq_one
  intro d hd
  exact harmonic_self (hs d hd) (clock_nonneg _)

theorem phiProduct_bounds (plan : Plan) (q horizon : ℕ) (v : Point) (hitCount : Point → ℕ)
    {U : ℝ} (hU0 : 0 ≤ U) (hq : q ≤ horizon)
    (hinc : ∀ j < horizon, 0 ≤ plan.increment j)
    (hlt2 : ∀ d ∈ shortDirections plan.cutoff, load plan v d horizon < 2)
    (hU : ∀ d ∈ shortDirections plan.cutoff, clock (load plan v d horizon) ≤ U)
    (hs : ∀ d ∈ shortDirections plan.cutoff, hitCount d < 2) :
    ((1 + U) ^ (shortDirections plan.cutoff).card)⁻¹ ≤ phiProduct plan q horizon v hitCount ∧
      phiProduct plan q horizon v hitCount ≤ (1 + U) ^ (shortDirections plan.cutoff).card := by
  have hU0 : 0 ≤ U := hU0
  have hmono : ∀ d ∈ shortDirections plan.cutoff,
      clock (load plan v d q) ≤ clock (load plan v d horizon) := by
    intro d hd
    have hq0 : 0 ≤ load plan v d q :=
      load_nonneg plan v d q fun j hj => hinc j (hj.trans_le hq)
    have hle : load plan v d q ≤ load plan v d horizon := by
      unfold load
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hq) fun j hj _ =>
        div_nonneg (mul_nonneg (hinc j (Finset.mem_range.mp hj)) (Nat.cast_nonneg _))
          (Nat.cast_nonneg _)
    exact clock_mono hq0 hle (hlt2 d hd)
  have hfac : ∀ d ∈ shortDirections plan.cutoff,
      (1 + U)⁻¹ ≤ shortLineHarmonic plan q horizon v d (hitCount d) ∧
        shortLineHarmonic plan q horizon v d (hitCount d) ≤ 1 + U := fun d hd =>
    harmonic_bounds (hs d hd) (clock_nonneg _) (hmono d hd) (hU d hd)
  have hinv_nn : 0 ≤ (1 + U)⁻¹ := inv_nonneg.mpr (by linarith)
  constructor
  · calc
      ((1 + U) ^ (shortDirections plan.cutoff).card)⁻¹
          = ((1 + U)⁻¹) ^ (shortDirections plan.cutoff).card := by rw [inv_pow]
      _ = ∏ _d ∈ shortDirections plan.cutoff, (1 + U)⁻¹ := by rw [Finset.prod_const]
      _ ≤ phiProduct plan q horizon v hitCount :=
          Finset.prod_le_prod₀ (fun _ _ => hinv_nn) fun d hd => (hfac d hd).1
  · calc
      phiProduct plan q horizon v hitCount
          ≤ ∏ _d ∈ shortDirections plan.cutoff, (1 + U) :=
          Finset.prod_le_prod₀ (fun d hd => hinv_nn.trans (hfac d hd).1) fun d hd => (hfac d hd).2
      _ = (1 + U) ^ (shortDirections plan.cutoff).card := by rw [Finset.prod_const]

end HarmonicAndPhiBounds

section OverlapCostBounds

private theorem inter_unions_card_le {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (l : List (Finset ι)) (pairBound : ℝ)
    (_hp_nn : 0 ≤ pairBound)
    (hpair : ∀ g ∈ l, ((s ∩ g).card : ℝ) ≤ pairBound) :
    ((s ∩ unions l).card : ℝ) ≤ (l.length : ℝ) * pairBound := by
  induction l with
  | nil => simp [unions]
  | cons g ts ih =>
    simp only [unions, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hsub : s ∩ (unions ts ∪ g) = (s ∩ unions ts) ∪ (s ∩ g) := by
      ext x; simp only [Finset.mem_inter, Finset.mem_union]; tauto
    have hle1 : ((s ∩ (unions ts ∪ g)).card : ℝ) ≤
        ((s ∩ unions ts).card : ℝ) + ((s ∩ g).card : ℝ) := by
      rw [hsub]
      exact_mod_cast Finset.card_union_le (s ∩ unions ts) (s ∩ g)
    have hts := ih fun g' hg' => hpair g' (List.mem_cons_of_mem g hg')
    have hg := hpair g (List.mem_cons_self)
    linarith

theorem overlapCost_le_of_pair_bound {ι : Type*} [DecidableEq ι] (p : ι → ℝ)
    (required : Finset ι) (sets : List (Finset ι)) (pMax pairBound reqBound : ℝ)
    (hp_le : ∀ x, p x ≤ pMax)
    (hreq : ∀ f ∈ sets, ((f ∩ required).card : ℝ) ≤ reqBound)
    (hpair : sets.Pairwise fun f g => ((f ∩ g).card : ℝ) ≤ pairBound)
    (hpMax : 0 ≤ pMax) (hpair_nn : 0 ≤ pairBound) :
    overlapCost p required sets ≤
      (sets.length : ℝ) * (2 * pMax) * (reqBound + ((sets.length : ℝ) - 1) * pairBound) := by
  induction sets with
  | nil => simp [overlapCost]
  | cons f tail ih =>
    rcases List.pairwise_cons.mp hpair with ⟨hf_tail, htail⟩
    have hreq_tail : ∀ g ∈ tail, ((g ∩ required).card : ℝ) ≤ reqBound := fun g hg =>
      hreq g (List.mem_cons_of_mem f hg)
    have hih := ih hreq_tail htail
    have hunion_card : ((f ∩ unions tail).card : ℝ) ≤ (tail.length : ℝ) * pairBound :=
      inter_unions_card_le f tail pairBound hpair_nn hf_tail
    have hset_card : ((f ∩ (unions tail ∪ required)).card : ℝ) ≤
        reqBound + (tail.length : ℝ) * pairBound := by
      have hsub : f ∩ (unions tail ∪ required) = (f ∩ required) ∪ (f ∩ unions tail) := by
        ext x; simp only [Finset.mem_inter, Finset.mem_union]; tauto
      have hle : ((f ∩ (unions tail ∪ required)).card : ℝ) ≤
          ((f ∩ required).card : ℝ) + ((f ∩ unions tail).card : ℝ) := by
        rw [hsub]
        exact_mod_cast Finset.card_union_le (f ∩ required) (f ∩ unions tail)
      linarith [hreq f List.mem_cons_self]
    have hterm : (∑ x ∈ f ∩ (unions tail ∪ required), 2 * p x) ≤
        (2 * pMax) * (reqBound + (tail.length : ℝ) * pairBound) := by
      calc
        ∑ x ∈ f ∩ (unions tail ∪ required), 2 * p x
            ≤ ∑ _x ∈ f ∩ (unions tail ∪ required), (2 * pMax) :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hp_le x) (by norm_num)
        _ = ((f ∩ (unions tail ∪ required)).card : ℝ) * (2 * pMax) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (reqBound + (tail.length : ℝ) * pairBound) * (2 * pMax) :=
          mul_le_mul_of_nonneg_right hset_card (by positivity)
        _ = (2 * pMax) * (reqBound + (tail.length : ℝ) * pairBound) := by ring
    have htail_adj : (tail.length : ℝ) * (2 * pMax) *
          (reqBound + ((tail.length : ℝ) - 1) * pairBound) ≤
        (tail.length : ℝ) * (2 * pMax) *
          (reqBound + (tail.length : ℝ) * pairBound) := by
      gcongr
      linarith
    simp only [overlapCost, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hsum : overlapCost p required tail + ∑ x ∈ f ∩ (unions tail ∪ required), 2 * p x ≤
        (tail.length : ℝ) * (2 * pMax) * (reqBound + (tail.length : ℝ) * pairBound) +
          (2 * pMax) * (reqBound + (tail.length : ℝ) * pairBound) :=
      add_le_add (hih.trans htail_adj) hterm
    refine hsum.trans_eq ?_
    ring

theorem roundOverlapCost_le (sc : Schedule) (r : ℕ) (s : State)
    (takeSet openSet : Finset Point) (pMax pairBound : ℝ)
    (hp_le : ∀ w : sc.grid, sampling sc r s w.val ≤ pMax)
    (hpair : ∀ x ∈ openSet, ∀ y ∈ openSet, x ≠ y →
      ((longBlockers sc r s x ∩ longBlockers sc r s y).card : ℝ) ≤ pairBound)
    (hp_nn : 0 ≤ pMax) (hpair_nn : 0 ≤ pairBound) :
    roundOverlapCost sc r s takeSet openSet ≤
      (openSet.card : ℝ) * (2 * pMax) *
        ((takeSet.card : ℝ) + ((openSet.card : ℝ) - 1) * pairBound) := by
  unfold roundOverlapCost roundBlockerSets
  have hnodup : openSet.toList.Nodup := Finset.nodup_toList openSet
  have hlen : (openSet.toList.map fun x => liftGrid sc.grid (longBlockers sc r s x)).length =
      openSet.card := by
    rw [List.length_map, Finset.length_toList]
  have hreq : ∀ f ∈ openSet.toList.map (fun x => liftGrid sc.grid (longBlockers sc r s x)),
      ((f ∩ liftGrid sc.grid takeSet).card : ℝ) ≤ (takeSet.card : ℝ) := by
    intro f _
    have hinj : ∀ a b : sc.grid, a.val = b.val → a = b := fun a b h => Subtype.ext h
    have hcard : (f ∩ liftGrid sc.grid takeSet).card ≤ takeSet.card := by
      refine Finset.card_le_card_of_injOn (fun w => w.val) ?_ ?_
      · intro w hw
        rw [Finset.mem_coe, Finset.mem_inter] at hw
        exact (mem_liftGrid sc.grid takeSet w).mp hw.2
      · intro a _ b _ h
        exact hinj a b h
    exact_mod_cast hcard
  have hpairList : (openSet.toList.map fun x => liftGrid sc.grid (longBlockers sc r s x)).Pairwise
      fun f g => ((f ∩ g).card : ℝ) ≤ pairBound := by
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ hnodup
    intro x y hx hy hne
    have hx' : x ∈ openSet := Finset.mem_toList.mp hx
    have hy' : y ∈ openSet := Finset.mem_toList.mp hy
    have hinj : ∀ a b : sc.grid, a.val = b.val → a = b := fun a b h => Subtype.ext h
    have hcard : (liftGrid sc.grid (longBlockers sc r s x) ∩
        liftGrid sc.grid (longBlockers sc r s y)).card ≤
        (longBlockers sc r s x ∩ longBlockers sc r s y).card := by
      refine Finset.card_le_card_of_injOn (fun w => w.val) ?_ ?_
      · intro w hw
        rw [Finset.mem_coe, Finset.mem_inter] at hw ⊢
        exact ⟨(mem_liftGrid _ _ w).mp hw.1, (mem_liftGrid _ _ w).mp hw.2⟩
      · intro a _ b _ h
        exact hinj a b h
    exact (Nat.cast_le (α := ℝ).mpr hcard).trans (hpair x hx' y hy' hne)
  have hbound := overlapCost_le_of_pair_bound (fun w : sc.grid => sampling sc r s w.val)
    (liftGrid sc.grid takeSet)
    (openSet.toList.map fun x => liftGrid sc.grid (longBlockers sc r s x))
    pMax pairBound (takeSet.card : ℝ)
    hp_le hreq hpairList hp_nn hpair_nn
  simpa [hlen] using hbound

end OverlapCostBounds

section LineLoadChordBridge

theorem lineVertices_card_chord_error {n a : ℕ} {b : ℤ} (hn : 0 < n) (ha : 0 < a)
    {x1 x2 y1 y2 : ℝ} (hx0 : 0 ≤ x1) (hx : x1 ≤ x2) (hx1 : x2 < 1)
    (hy0 : 0 ≤ y1) (hy : y1 ≤ y2) (hy1 : y2 < 1)
    (rect grid : Finset Point) (v : Point)
    (hGrid : ∀ p, p ∈ grid ↔ inGrid n p)
    (hRect : ∀ p ∈ grid, p ∈ rect ↔
      x1 * n ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ x2 * n ∧ y1 * n ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ y2 * n)
    (hPrim : Int.gcd (a : ℤ) b = 1) :
    |((lineVertices (grid ∩ rect) v (a, b)).card : ℝ) / n -
        chordLength x1 x2 y1 y2 ((v.1 : ℝ) / n) ((v.2 : ℝ) / n) ((b : ℝ) / a) / a| ≤
      1 / n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let lo : ℤ := -((n : ℤ) + v.1.natAbs + 1)
  let hi : ℤ := (n : ℤ) + v.1.natAbs + 1
  have hcov : ∀ t : ℤ,
      (x1 * n ≤ (v.1 + t * a : ℤ) ∧ (v.1 + t * a : ℤ) ≤ x2 * n ∧
       y1 * n ≤ (v.2 + t * b : ℤ) ∧ (v.2 + t * b : ℤ) ≤ y2 * n) → t ∈ Finset.Icc lo hi := by
    intro t ⟨h1, h2, _, _⟩
    have h0_le : 0 ≤ v.1 + t * a := by
      have h0R : (0 : ℝ) ≤ (v.1 + t * a : ℤ) := le_trans (mul_nonneg hx0 hn_pos.le) h1
      exact_mod_cast h0R
    have hlt_n : v.1 + t * a < n := by
      have hltR : ((v.1 + t * a : ℤ) : ℝ) < (n : ℝ) :=
        lt_of_le_of_lt h2 (by nlinarith [hn_pos, hx1])
      exact_mod_cast hltR
    have hta_abs : (t * a).natAbs ≤ n + v.1.natAbs := by omega
    have ha1 : 1 ≤ a := ha
    have ht_abs : t.natAbs ≤ (t * a).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.le_mul_of_pos_right t.natAbs ha1
    rw [Finset.mem_Icc]
    dsimp [lo, hi]
    omega
  let S := (Finset.Icc lo hi).filter fun t =>
    x1 * n ≤ (v.1 + t * a : ℤ) ∧ (v.1 + t * a : ℤ) ≤ x2 * n ∧
    y1 * n ≤ (v.2 + t * b : ℤ) ∧ (v.2 + t * b : ℤ) ≤ y2 * n
  have hcard : (lineVertices (grid ∩ rect) v (a, b)).card = S.card := by
    symm
    refine Finset.card_bij (fun t _ => pointAt v (a, b) t) ?_ ?_ ?_
    · intro t ht
      have hrect := (Finset.mem_filter.mp ht).2
      have hin : inGrid n (pointAt v (a, b) t) := by
        dsimp [pointAt, inGrid]
        have hxlo : (0 : ℝ) ≤ (v.1 + t * a : ℤ) :=
          le_trans (mul_nonneg hx0 hn_pos.le) hrect.1
        have hxhi : ((v.1 + t * a : ℤ) : ℝ) < n :=
          lt_of_le_of_lt hrect.2.1 (by nlinarith [hn_pos, hx1])
        have hylo : (0 : ℝ) ≤ (v.2 + t * b : ℤ) :=
          le_trans (mul_nonneg hy0 hn_pos.le) hrect.2.2.1
        have hyhi : ((v.2 + t * b : ℤ) : ℝ) < n :=
          lt_of_le_of_lt hrect.2.2.2 (by nlinarith [hn_pos, hy1])
        refine ⟨by exact_mod_cast hxlo, by exact_mod_cast hxhi,
          by exact_mod_cast hylo, by exact_mod_cast hyhi⟩
      have hpg : pointAt v (a, b) t ∈ grid := (hGrid _).mpr hin
      have hpr : pointAt v (a, b) t ∈ rect := (hRect _ hpg).mpr hrect
      have hdet : detFromLine v (a, b) (pointAt v (a, b) t) = 0 := by
        unfold detFromLine pointAt
        dsimp
        ring
      exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hpg, hpr⟩, hdet⟩
    · intro t1 _ t2 _ heq
      have h1 : v.1 + t1 * a = v.1 + t2 * a := congrArg Prod.fst heq
      have h2 : t1 * (a : ℤ) = t2 * (a : ℤ) := by omega
      exact mul_right_cancel₀ (by exact_mod_cast ha.ne') h2
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpint, hdet⟩
      rcases Finset.mem_inter.mp hpint with ⟨hpg, hpr⟩
      have hrect := (hRect p hpg).mp hpr
      obtain ⟨t, ht_eq⟩ := PrimitiveLineHitting.exists_pointAt_of_det_zero hPrim hdet
      have hrect_t :
          x1 * n ≤ (v.1 + t * a : ℤ) ∧ (v.1 + t * a : ℤ) ≤ x2 * n ∧
          y1 * n ≤ (v.2 + t * b : ℤ) ∧ (v.2 + t * b : ℤ) ≤ y2 * n := by
        rw [← ht_eq] at hrect
        exact hrect
      exact ⟨t, Finset.mem_filter.mpr ⟨hcov t hrect_t, hrect_t⟩, ht_eq⟩
  rw [hcard]
  exact discrete_chord_card_error hn ha hx hy v.1 v.2 lo hi hcov

end LineLoadChordBridge

end NibblePhiBounds

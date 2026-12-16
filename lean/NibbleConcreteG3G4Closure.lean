import NibbleConcreteG2Closure
import NibbleCertifiedLineLoad

/-! Concrete `(G3)` and `(G4)` asymptotic union closures on `certifiedSchedule cutoff0 eta0`:
1. `sMed_certified_shell_tail_le`: specializes `NibbleG3G4Closure.sMed_shell_tail_le`
   to `cutoff0` and `threshold := n^(eta0/10)` with `θ = 1`.
2. `sMed_certified_union_tendsto_zero`: proves that the union over `n^2` vertices and
   `certifiedRounds eta0 n` rounds of `exp(-(n^(eta0/10)) + C)` vanishes as `n → ∞`.
3. `freedman_certified_union_tendsto_zero`: proves that the union over `n^4` martingales
   and `certifiedRounds eta0 n` rounds of `2 * n^(-25)` vanishes as `n → ∞`. -/

open GridLineSupports RawNibbleProcess RawNibbleLaw
open NibbleClockWeights NibbleDirectionSupports
open NibbleConcreteInstantiation CertificateScheduleSetup NibbleAsymptoticRates
open NibbleG1G2Closure NibbleG3G4Closure NibbleConcreteG1G2G3G4Defs
open NibbleMedFirstHitLoad NibbleMedInputs NibbleGammaEventOne
open NibbleCertifiedLineLoad NibbleMedDirectionBudget
open Filter
open scoped BigOperators Topology Classical

namespace NibbleConcreteG3G4Closure

noncomputable def medTheta : ℝ := eta0 * cutoff0 / (200 * densityBound0)

theorem medTheta_pos : 0 < medTheta := by
  norm_num [medTheta, eta0, cutoff0, densityBound0]

theorem med_load_scale_le {n : ℕ} (hn : 1 ≤ n) (q : ℕ) (v d : Point)
    (hd : d ∈ (shortDirections (aStar0 n)).filter (fun d => cutoff0 < directionSize d)) :
    medTheta * load (certifiedPlan cutoff0 eta0 n) v d q ≤ eta0 / 100 := by
  obtain ⟨hd, ha⟩ := Finset.mem_filter.mp hd
  obtain ⟨hsize, hprim, _⟩ := mem_shortDirections_iff.mp hd
  have hdir : (0 : ℝ) < directionSize d := by exact_mod_cast (Nat.zero_le cutoff0).trans_lt ha
  have hcut : (cutoff0 : ℝ) ≤ directionSize d := by exact_mod_cast ha.le
  have h := certifiedPlan_line_load_le cutoff0 eta0 n q v d hprim
    ((Nat.zero_le cutoff0).trans_lt ha) (hsize.trans (aStar0_le_side hn))
  have hB : densityBound0 ≠ 0 := by norm_num [densityBound0]
  calc
    _ ≤ medTheta * (2 * densityBound0 / (directionSize d : ℝ)) :=
      mul_le_mul_of_nonneg_left h medTheta_pos.le
    _ = (eta0 / 100) * (cutoff0 / (directionSize d : ℝ)) := by
      unfold medTheta
      field_simp
      <;> ring
    _ ≤ eta0 / 100 := by
      calc
        _ ≤ (eta0 / 100) * 1 := mul_le_mul_of_nonneg_left ((div_le_one hdir).mpr hcut)
          (div_nonneg eta0_pos.le (by norm_num))
        _ = _ := mul_one _

theorem sMed_certified_moment_le {n : ℕ} (hn : 1 ≤ n) (q : ℕ) (v : Point)
    (k floor : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hinc : ∀ r, 0 ≤ (certifiedPlan cutoff0 eta0 n).increment r)
    (hk : ∀ r < q, 0 ≤ k r ∧ k r ≤ K) (hf : ∀ r < q, 0 ≤ floor r) :
    let plan := certifiedPlan cutoff0 eta0 n
    let D := (shortDirections (aStar0 n)).filter (fun d => cutoff0 < directionSize d)
    (∑ r ∈ Finset.range q, ∑ d ∈ D, (Real.exp (medTheta * futureLoad plan q r v d) - 1) *
        g3HitCap plan v k floor r d) ≤
      ((1 + eta0 / 100) * medTheta) * (K * (1 / 2 : ℝ) * (∑ d ∈ D, load plan v d q ^ 2) +
        (∑ d ∈ D, load plan v d q) * ∑ r ∈ Finset.range q, plan.increment r * floor r) := by
  exact g3HitCap_exp_sum_le _ q v _ k floor medTheta (eta0 / 100) K hinc medTheta_pos.le
    (by norm_num [eta0]) (by norm_num [eta0]) hK hk hf (fun d hd => med_load_scale_le hn q v d hd)

theorem med_load_sum_le {n : ℕ} (hn : 1 ≤ n) (q : ℕ) (v : Point) :
    (∑ d ∈ (shortDirections (aStar0 n)).filter (fun d => cutoff0 < directionSize d),
      load (certifiedPlan cutoff0 eta0 n) v d q) ≤
      8 * densityBound0 * (aStar0 n : ℝ) := by
  have hB : 0 ≤ densityBound0 := by norm_num [densityBound0]
  calc
    _ ≤ ∑ d ∈ (shortDirections (aStar0 n)).filter (fun d => cutoff0 < directionSize d),
        2 * densityBound0 / (directionSize d : ℝ) := by
      refine Finset.sum_le_sum fun d hd => ?_
      obtain ⟨hd, ha⟩ := Finset.mem_filter.mp hd
      obtain ⟨hsize, hprim, _⟩ := mem_shortDirections_iff.mp hd
      exact certifiedPlan_line_load_le cutoff0 eta0 n q v d hprim
        ((Nat.zero_le cutoff0).trans_lt ha) (hsize.trans (aStar0_le_side hn))
    _ ≤ ∑ a ∈ Finset.Ioc cutoff0 (aStar0 n), 4 * (a : ℝ) * (2 * densityBound0 / (a : ℝ)) :=
      med_shell_sum_le (aStar0 n) cutoff0 _ (fun a _ => div_nonneg (mul_nonneg (by norm_num) hB) (Nat.cast_nonneg a))
    _ = ∑ _a ∈ Finset.Ioc cutoff0 (aStar0 n), 8 * densityBound0 := by
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha0 : 0 < a := (Nat.zero_le cutoff0).trans_lt (Finset.mem_Ioc.mp ha).1
      have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha0.ne'
      field_simp [ha'] <;> ring
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le (aStar0 n) cutoff0)
        (mul_nonneg (by norm_num) hB)

theorem med_excess_tail_le {n main err : ℝ} (hn : 1 ≤ n) :
    Real.exp (-(medTheta * (main + eta0 / 25 * Real.log n)) + (medTheta * main + err)) ≤
      Real.exp err * n ^ (-20 : ℝ) := by
  have hexp : 20 ≤ medTheta * (eta0 / 25) := by
    unfold medTheta
    have h := cutoff0_excess_exponent_gt.le
    convert h using 1
    ring
  have hlog := Real.log_nonneg hn
  have hn' : 0 < n := zero_lt_one.trans_le hn
  have hpow : Real.exp ((-20 : ℝ) * Real.log n) = n ^ (-20 : ℝ) := by
    rw [Real.rpow_def_of_pos hn', mul_comm]
  calc
    _ ≤ Real.exp (err + (-20 : ℝ) * Real.log n) := by
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_right hexp hlog]
    _ = _ := by rw [Real.exp_add, hpow]

/-- Logarithmic excess in the medium-line load, as used in the compensator estimate.
`momentMain` is the discrete quadratic load term and `momentError` bounds its
additive remainder. -/
theorem sMed_certified_log_tail_le (plan : Plan) (q aStar : ℕ) (v : Point)
    (active : ℕ → State → Prop) (k floor : ℕ → ℝ) (n momentMain momentError : ℝ)
    (hn : 1 ≤ n) (hinc : ∀ r, 0 ≤ plan.increment r)
    (hk : ∀ r, 0 ≤ k r) (hf : ∀ r, 0 ≤ floor r)
    (hactive : ∀ r s bits, active (r + 1) (transition (schedule plan) r s bits) → active r s)
    (hG3 : ∀ r < q, ∀ s, Reachable (schedule plan) r 0 initial s → active r s →
      ∀ d ∈ (shortDirections aStar).filter (fun d => plan.cutoff < directionSize d),
        (lineVertices plan.grid v d ∩ s.raw).card ≤ 1 →
        hittingWeight (schedule plan) r s (lineVertices plan.grid v d) ≤
          k r * ((lineVertices (plan.grid ∩ plan.rectangle r) v d).card : ℝ) / plan.side + floor r)
    (hbudget :
      ∑ r ∈ Finset.range q, ∑ d ∈ (shortDirections aStar).filter (fun d => plan.cutoff < directionSize d),
        (Real.exp (medTheta * futureLoad plan q r v d) - 1) * g3HitCap plan v k floor r d ≤
        medTheta * momentMain + momentError) :
    expectationFrom (schedule plan) (fun out =>
      if active q out ∧ momentMain + eta0 / 25 * Real.log n ≤
        ∑ d ∈ (shortDirections aStar).filter (fun d => plan.cutoff < directionSize d),
          singleHitLoad plan q v d out
      then (1 : ℝ) else 0) q 0 initial ≤ Real.exp momentError * n ^ (-20 : ℝ) := by
  refine (sMed_load_tail_le_of_G3 plan q aStar v active k floor medTheta
    (momentMain + eta0 / 25 * Real.log n) hinc medTheta_pos.le hk hf hactive hG3).trans ?_
  exact (Real.exp_le_exp.mpr (add_le_add le_rfl hbudget)).trans (med_excess_tail_le hn)

theorem sMed_log_union_tendsto_zero (C : ℝ) :
    Tendsto (fun n : ℕ =>
      (certifiedRounds eta0 n : ℝ) * ((RawNibbleTarget.grid n).card : ℝ) *
        (Real.exp C * (n : ℝ) ^ (-20 : ℝ))) atTop (𝓝 0) := by
  let L : ℝ := certifiedStages.length
  let dom (n : ℕ) : ℝ := (B0 * Real.exp C) * (n : ℝ) ^ (-(18 - eta0 / 5)) +
    (L * Real.exp C) * (n : ℝ) ^ (-18 : ℝ)
  have hb : 0 < 18 - eta0 / 5 := by norm_num [eta0]
  have hdom : Tendsto dom atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      ((tendsto_natCast_rpow_neg_atTop hb).const_mul (B0 * Real.exp C)).add
        ((tendsto_natCast_rpow_neg_atTop (show (0 : ℝ) < 18 by norm_num)).const_mul (L * Real.exp C))
  refine tendsto_zero_of_eventually_nonneg_le (Eventually.of_forall fun n => by positivity) ?_ hdom
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_one.trans_le hn)
  have hgrid : ((RawNibbleTarget.grid n).card : ℝ) = (n : ℝ) ^ (2 : ℝ) := by
    rw [NibbleConcreteEventOneClosure.grid_card_eq, Nat.cast_pow]
    norm_num
  rw [hgrid]
  calc
    _ ≤ ((n : ℝ) ^ (eta0 / 5) * B0 + L) * (n : ℝ) ^ (2 : ℝ) *
        (Real.exp C * (n : ℝ) ^ (-20 : ℝ)) := by
      gcongr
      exact certifiedSchedule_round_count_le eta0 n
    _ = (B0 * Real.exp C) * ((n : ℝ) ^ (eta0 / 5) * ((n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (-20 : ℝ))) +
        (L * Real.exp C) * ((n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (-20 : ℝ)) := by ring
    _ = dom n := by
      have he : eta0 / 5 + (-18 : ℝ) = -(18 - eta0 / 5) := by ring
      simp only [← Real.rpow_add hnR, he, show (2 : ℝ) + -20 = -18 by norm_num, dom]

theorem sMed_certified_shell_tail_le (plan : Plan) (q aStar : ℕ) (v : Point)
    (active : ℕ → State → Prop) (k floor : ℕ → ℝ) (shellCap : ℕ → ℕ → ℝ) (n : ℕ)
    (hinc : ∀ r, 0 ≤ plan.increment r)
    (hk : ∀ r, 0 ≤ k r) (hf : ∀ r, 0 ≤ floor r)
    (hactive : ∀ r s bits, active (r + 1) (transition (schedule plan) r s bits) → active r s)
    (hG3 : ∀ r < q, ∀ s, Reachable (schedule plan) r 0 initial s → active r s →
      ∀ d ∈ (shortDirections aStar).filter (fun d => cutoff0 < directionSize d),
        (lineVertices plan.grid v d ∩ s.raw).card ≤ 1 →
        hittingWeight (schedule plan) r s (lineVertices plan.grid v d) ≤
          k r * ((lineVertices (plan.grid ∩ plan.rectangle r) v d).card : ℝ) / plan.side + floor r)
    (hcut : plan.cutoff = cutoff0)
    (hshell_nn : ∀ r ∈ Finset.range q, ∀ a ∈ Finset.Ioc cutoff0 aStar, 0 ≤ shellCap r a)
    (hshell : ∀ r ∈ Finset.range q,
      ∀ d ∈ (shortDirections aStar).filter (fun d => cutoff0 < directionSize d),
        (Real.exp (futureLoad plan q r v d) - 1) * g3HitCap plan v k floor r d ≤
          shellCap r (directionSize d)) :
    let D := (shortDirections aStar).filter (fun d => cutoff0 < directionSize d)
    expectationFrom (schedule plan) (fun out =>
      if active q out ∧ (n : ℝ) ^ (eta0 / 10) ≤ ∑ d ∈ D, singleHitLoad plan q v d out
      then (1 : ℝ) else 0) q 0 initial ≤
    Real.exp (-((n : ℝ) ^ (eta0 / 10)) +
      ∑ r ∈ Finset.range q, ∑ a ∈ Finset.Ioc cutoff0 aStar, 4 * (a : ℝ) * shellCap r a) := by
  simpa only [one_mul] using sMed_shell_tail_le plan q cutoff0 aStar v active k floor shellCap
    1 ((n : ℝ) ^ (eta0 / 10)) hinc zero_le_one hk hf hactive hG3 hcut hshell_nn
    (fun r hr d hd => by simpa only [one_mul] using hshell r hr d hd)

theorem sMed_certified_union_tendsto_zero (C : ℝ) :
    Tendsto (fun n : ℕ =>
      (certifiedRounds eta0 n : ℝ) * ((RawNibbleTarget.grid n).card : ℝ) *
        Real.exp (-((n : ℝ) ^ (eta0 / 10)) + C)) atTop (𝓝 0) := by
  let D : ℝ := (certifiedStages.map NibbleRectanglePlan.RectangleStage.density).sum
  let L : ℝ := (certifiedStages.length : ℝ)
  have hD : 0 ≤ D := List.sum_nonneg fun x hx => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    exact certifiedStages_density_nonneg r hr
  have hL : 0 ≤ L := Nat.cast_nonneg _
  let eC : ℝ := Real.exp C
  let dom : ℕ → ℝ := fun n =>
    (D * eC) * ((n : ℝ) ^ (2 + eta0 / 5) * Real.exp (-((n : ℝ) ^ (eta0 / 10)))) +
    (L * eC) * ((n : ℝ) ^ (2 : ℝ) * Real.exp (-((n : ℝ) ^ (eta0 / 10))))
  have hdom_lim : Tendsto dom atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ =>
        (D * eC) * ((n : ℝ) ^ (2 + eta0 / 5) * Real.exp (-((n : ℝ) ^ (eta0 / 10)))))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_rpow_mul_exp_neg_rpow (A := 2 + eta0 / 5) (α := eta0 / 10)
          (by unfold eta0; norm_num)).const_mul (D * eC)
    have h2 : Tendsto (fun n : ℕ =>
        (L * eC) * ((n : ℝ) ^ (2 : ℝ) * Real.exp (-((n : ℝ) ^ (eta0 / 10)))))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_rpow_mul_exp_neg_rpow (A := 2) (α := eta0 / 10)
          (by unfold eta0; norm_num)).const_mul (L * eC)
    simpa only [add_zero] using h1.add h2
  refine tendsto_zero_of_eventually_nonneg_le ?_ ?_ hdom_lim
  · refine Eventually.of_forall fun n => by positivity
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn1)
    have hR := certifiedSchedule_round_count_le eta0 n
    have hgrid : ((RawNibbleTarget.grid n).card : ℝ) = (n : ℝ) ^ (2 : ℝ) := by
      rw [NibbleConcreteEventOneClosure.grid_card_eq, Nat.cast_pow]
      norm_num
    have hexp_eq : Real.exp (-((n : ℝ) ^ (eta0 / 10)) + C) =
        eC * Real.exp (-((n : ℝ) ^ (eta0 / 10))) := by
      dsimp [eC]
      rw [← Real.exp_add, add_comm]
    calc
      (certifiedRounds eta0 n : ℝ) * ((RawNibbleTarget.grid n).card : ℝ) *
          Real.exp (-((n : ℝ) ^ (eta0 / 10)) + C)
          ≤ ((n : ℝ) ^ (eta0 / 5) * D + L) * (n : ℝ) ^ (2 : ℝ) *
              (eC * Real.exp (-((n : ℝ) ^ (eta0 / 10)))) := by
            rw [hgrid, hexp_eq]
            gcongr
      _ = (D * eC) * (((n : ℝ) ^ (eta0 / 5) * (n : ℝ) ^ (2 : ℝ)) *
              Real.exp (-((n : ℝ) ^ (eta0 / 10)))) +
          (L * eC) * ((n : ℝ) ^ (2 : ℝ) * Real.exp (-((n : ℝ) ^ (eta0 / 10)))) := by ring
      _ = dom n := by
            rw [← Real.rpow_add hn_pos]
            dsimp [dom]
            congr 3
            ring_nf

theorem freedman_certified_union_tendsto_zero :
    Tendsto (fun n : ℕ =>
      (certifiedRounds eta0 n : ℝ) * ((NibbleConcreteG2Closure.g2Checks n).card : ℝ) *
        (2 * (n : ℝ) ^ (-25 : ℝ))) atTop (𝓝 0) :=
  NibbleConcreteG2Closure.g2_certified_union_tendsto_zero 2 (by norm_num)

end NibbleConcreteG3G4Closure

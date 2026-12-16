import NibbleAggregateClosure
import NibbleCertifiedPlanMass

/-! Reduces the final sampling-mass and deletion inputs to the compensated
count of the actual active rectangle. -/

open GridLineSupports RawNibbleProcess RawNibbleLaw
open CertificateScheduleSetup NibbleConcreteInstantiation NibbleConcreteG1G2G3G4Defs
open NibbleAggregateClosure NibbleCertifiedPlanMass NibbleGammaEventOne NibbleClosuresG2Conflict
open NibbleReplayHistory NibbleAsymptoticRates Filter
open scoped BigOperators Classical Topology

namespace NibbleAggregatePlanClosure

private noncomputable abbrev sc₀ (n : ℕ) : Schedule := certifiedSchedule cutoff0 eta0 n
private noncomputable abbrev R₀ (n : ℕ) : ℕ := certifiedRounds eta0 n

def activeCompensatedCount (n t : ℕ) (s : State) (err : ℝ) : Prop :=
  let sc := sc₀ n
  let W := hittingWeight sc t s (sc.rectangle t)
  let μ := ((sc.rectangle t).card : ℝ) / n
  (1 - err) * μ ≤ W ∧ W ≤ (1 + err) * μ ∧
  ∀ v ∈ candidates sc t s, (n : ℝ) ^ (-((249 : ℝ) / 250) - eta0 / 10) ≤ compensator sc t s v

theorem activeCompensatedCount_initial (n : ℕ) (hn : 1 ≤ (n : ℝ)) :
    activeCompensatedCount n 0 initial 0 := by
  have hcandidates : candidates (sc₀ n) 0 initial = (sc₀ n).rectangle 0 := by
    ext v
    rw [mem_candidates_iff]
    refine ⟨fun h => h.2.1, fun h => ⟨certified_rectangle_subset n 0 h, h, ?_⟩⟩
    simp [initial, OpenFlipWitness.IsOpen]
  have hcomp (v : Point) : compensator (sc₀ n) 0 initial v = 1 :=
    NibbleClockWeights.schedule_compensator_initial (NibbleCertifiedLineLoad.certifiedPlan cutoff0 eta0 n) v
  have hw : hittingWeight (sc₀ n) 0 initial ((sc₀ n).rectangle 0) =
      ((sc₀ n).rectangle 0).card / (n : ℝ) := by
    simp only [hittingWeight, eligible, hcandidates, Finset.inter_self, hcomp, mul_one,
      Finset.sum_const, nsmul_eq_mul]
    change _ * (1 / (n : ℝ)) = _
    rw [mul_one_div]
  unfold activeCompensatedCount
  dsimp only
  rw [hw]
  refine ⟨by simp, by simp, fun v _ => ?_⟩
  rw [hcomp]
  exact Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num [eta0])

theorem sampling_sum_eq_compensated (n t : ℕ) (s : State) (hn : 1 ≤ (n : ℝ))
    (hZ : ∀ v ∈ candidates (sc₀ n) t s,
      (n : ℝ) ^ (-((249 : ℝ) / 250) - eta0 / 10) ≤ compensator (sc₀ n) t s v) :
    (∑ v ∈ candidates (sc₀ n) t s, sampling (sc₀ n) t s v) =
      (sc₀ n).increment t * hittingWeight (sc₀ n) t s ((sc₀ n).rectangle t) := by
  have hsubset : candidates (sc₀ n) t s ⊆ (sc₀ n).rectangle t :=
    fun v hv => ((mem_candidates_iff _ _ _ _).mp hv).2.1
  have hside : (sc₀ n).side = n := rfl
  rw [hittingWeight, eligible, Finset.inter_eq_left.mpr hsubset, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [(certified_sampling_eq_ratio n t s v hn hv (hZ v hv)).1, mul_one_div]
  rw [hside]

theorem goodPrefix_on_replayed_prefix (sc : Schedule) (P : ℕ → State → Prop)
    {t R : ℕ} {out : State} (ht : t ≤ R) (h : GoodPrefix sc P R out) :
    GoodPrefix sc P t (run sc (decode out) t) := by
  intro j hj
  rw [replay_eq sc (decode out) (show j + 1 ≤ t from hj)]
  exact h j (hj.trans_le ht)

theorem goodPrefix_run_last (sc : Schedule) (P : ℕ → State → Prop)
    (bits : ℕ → Point → Bool) (t : ℕ)
    (h : GoodPrefix sc P (t + 1) (run sc bits (t + 1))) :
    P (t + 1) (run sc bits (t + 1)) := by
  have ht := h t (Nat.lt_succ_self t)
  rwa [replay_eq sc bits le_rfl] at ht

theorem activeCompensatedCount_mono (n t : ℕ) (s : State) {a b : ℝ} (hab : a ≤ b)
    (h : activeCompensatedCount n t s a) : activeCompensatedCount n t s b := by
  unfold activeCompensatedCount at h ⊢
  dsimp only at h ⊢
  have hμ : 0 ≤ (((sc₀ n).rectangle t).card : ℝ) / n := by positivity
  exact ⟨(mul_le_mul_of_nonneg_right (sub_le_sub_left hab 1) hμ).trans h.1,
    h.2.1.trans (mul_le_mul_of_nonneg_right (add_le_add_right hab 1) hμ), h.2.2⟩

theorem activeCount_of_good_prefix (n : ℕ) (hn : 1 ≤ (n : ℝ)) (P : ℕ → State → Prop)
    {err : ℝ} (he : 0 ≤ err)
    (hP : ∀ t < R₀ n, ∀ s, 0 < t → P t s → activeCompensatedCount n t s err)
    (t : ℕ) (ht : t < R₀ n) (s : State) (hr : ∃ bits, s = run (sc₀ n) bits t)
    (hg : GoodPrefix (sc₀ n) P t s) : activeCompensatedCount n t s err := by
  obtain ⟨bits, rfl⟩ := hr
  cases t with
  | zero => exact activeCompensatedCount_mono n 0 initial he (activeCompensatedCount_initial n hn)
  | succ t =>
    exact hP (t + 1) ht _ (Nat.succ_pos t) (goodPrefix_run_last _ P bits t hg)

theorem plan_mean_lower (n : ℕ) (hn : 96 ≤ n) (P : ℕ → State → Prop) (err : ℝ)
    (he0 : 0 ≤ err) (he1 : err ≤ 1) (out : State)
    (hgood : GoodPrefix (sc₀ n) P (R₀ n) out)
    (hinc : ∀ t, 0 ≤ (sc₀ n).increment t)
    (hcount : ∀ t < R₀ n, ∀ s, (∃ bits, s = run (sc₀ n) bits t) →
      GoodPrefix (sc₀ n) P t s → activeCompensatedCount n t s err) :
    (1 - (err + 192 / (n : ℝ))) * (144193 / 96000 : ℝ) * n ≤
      ∑ t ∈ Finset.range (R₀ n),
        ∑ v ∈ candidates (sc₀ n) t (run (sc₀ n) (decode out) t),
          sampling (sc₀ n) t (run (sc₀ n) (decode out) t) v := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hnR := zero_lt_one.trans_le hn1
  have hstep (t : ℕ) (ht : t ∈ Finset.range (R₀ n)) :
      (1 - err) * ((sc₀ n).increment t * ((sc₀ n).rectangle t).card / n) ≤
        ∑ v ∈ candidates (sc₀ n) t (run (sc₀ n) (decode out) t),
          sampling (sc₀ n) t (run (sc₀ n) (decode out) t) v := by
    have htR := Finset.mem_range.mp ht
    have hct := hcount t htR _ ⟨decode out, rfl⟩ (goodPrefix_on_replayed_prefix _ _ htR.le hgood)
    rw [sampling_sum_eq_compensated _ _ _ hn1 hct.2.2]
    calc
      (1 - err) * ((sc₀ n).increment t * ((sc₀ n).rectangle t).card / n)
          = (sc₀ n).increment t * ((1 - err) * (((sc₀ n).rectangle t).card / n)) := by ring
      _ ≤ (sc₀ n).increment t * hittingWeight (sc₀ n) t (run (sc₀ n) (decode out) t) ((sc₀ n).rectangle t) :=
            mul_le_mul_of_nonneg_left hct.1 (hinc t)
  calc
    _ ≤ (1 - err) * ((144193 / 96000 : ℝ) * ((n : ℝ) - 192)) := by
      have hmul : (192 / (n : ℝ)) * n = 192 := div_mul_cancel₀ _ hnR.ne'
      have h : (1 - (err + 192 / (n : ℝ))) * (144193 / 96000 : ℝ) * n =
          (1 - err) * ((144193 / 96000 : ℝ) * n) - (144193 / 96000 : ℝ) * 192 := by
        calc
          _ = (1 - err) * ((144193 / 96000 : ℝ) * n) -
                (144193 / 96000 : ℝ) * ((192 / (n : ℝ)) * n) := by ring
          _ = _ := by rw [hmul]
      rw [h]
      linarith
    _ ≤ (1 - err) * plannedDraws n := mul_le_mul_of_nonneg_left (plannedDraws_lower hn) (sub_nonneg.mpr he1)
    _ ≤ _ := by
      unfold plannedDraws
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hstep

theorem active_weight_le_two_side (n t : ℕ) (s : State) (err : ℝ)
    (hn : 0 < n) (he : err ≤ 1) (hcount : activeCompensatedCount n t s err) :
    hittingWeight (sc₀ n) t s ((sc₀ n).rectangle t) ≤ 2 * (n : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hcard := Finset.card_le_card (certified_rectangle_subset n t)
  rw [NibbleConcreteEventOneClosure.grid_card_eq] at hcard
  have hratio : ((sc₀ n).rectangle t).card / (n : ℝ) ≤ n := by
    apply (div_le_iff₀ hnR).mpr
    rw [← pow_two]
    exact_mod_cast hcard
  have hr0 : 0 ≤ ((sc₀ n).rectangle t).card / (n : ℝ) := by positivity
  calc
    _ ≤ (1 + err) * (((sc₀ n).rectangle t).card / (n : ℝ)) := hcount.2.1
    _ ≤ 2 * (((sc₀ n).rectangle t).card / (n : ℝ)) := mul_le_mul_of_nonneg_right (by linarith) hr0
    _ ≤ _ := mul_le_mul_of_nonneg_left hratio (by norm_num)

theorem certified_target_of_active_counts
    (P : ℕ → ℕ → State → Prop) (pBad err : ℕ → ℝ) {Cw : ℝ} (hCw : 0 ≤ Cw)
    (hBadLimit : Tendsto pBad atTop (𝓝 0)) (hErrLimit : Tendsto err atTop (𝓝 0))
    (hBad : ∀ᶠ n in atTop, (∑ t ∈ Finset.range (R₀ n), failureMass n (P n) t) ≤ pBad n)
    (hCounts : ∀ᶠ n in atTop, 0 ≤ err n ∧ ∀ t < R₀ n, ∀ s,
      (∃ bits, s = run (sc₀ n) bits t) → GoodPrefix (sc₀ n) (P n) t s →
      activeCompensatedCount n t s (err n))
    (hWeights : ∀ᶠ n in atTop, ∀ t < R₀ n, ∀ s,
      Reachable (sc₀ n) t 0 initial s → GoodPrefix (sc₀ n) (P n) t s →
      ∃ D Q : ℝ, 0 ≤ D ∧ 0 ≤ Q ∧ D + Q ≤ Cw * Real.log (n : ℝ) ∧
        (∀ w ∈ candidates (sc₀ n) t s, candidateActiveWeight (sc₀ n) t s w ≤ D) ∧
        (∀ w ∈ candidates (sc₀ n) t s, candidateCodegreeWeight (sc₀ n) t s w ≤ Q)) :
    ∀ᶠ n in atTop, GridDensityTarget.target n := by
  have hratio : Tendsto (fun n : ℕ => 192 / (n : ℝ)) atTop (𝓝 0) := by
    have h := (tendsto_natCast_rpow_neg_atTop (c := 1) one_pos).const_mul (192 : ℝ)
    simpa only [Real.rpow_neg_one, div_eq_mul_inv, mul_zero] using h
  have hδ := hErrLimit.add hratio
  rw [add_zero] at hδ
  have hle := hErrLimit.eventually_le_const (by norm_num : (0 : ℝ) < 1)
  have hs := certifiedSchedule_setup cutoff0 eta0
  refine certified_target_of_aggregate_estimates P pBad (fun n => err n + 192 / (n : ℝ))
    hCw hBadLimit hδ hBad ?_ ?_
  · filter_upwards [hCounts, hle, hs, eventually_ge_atTop (96 : ℕ)] with n hcount he hsetup hn
    refine ⟨add_nonneg hcount.1 (by positivity), ?_⟩
    intro out hout
    exact plan_mean_lower n hn (P n) (err n) hcount.1 he out hout hsetup.2.2.1 hcount.2
  · filter_upwards [hWeights, hCounts, hle, eventually_gt_atTop (0 : ℕ)] with n hw hc he hn
    intro t ht s hr hg
    obtain ⟨D, Q, hd, hq, hlim, hactive, hpair⟩ := hw t ht s hr hg
    exact ⟨D, Q, hd, hq, hlim, hactive, hpair, active_weight_le_two_side n t s (err n) hn he
      (hc.2 t ht s ⟨decode s, (reachable_replay _ _ _ hr).symm⟩ hg)⟩

end NibbleAggregatePlanClosure

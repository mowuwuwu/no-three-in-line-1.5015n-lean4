import NibbleG3shortFreedman

/-! Part 2 (`BitExposureHelpers` + `BitExposureMartingale`) of the unconditional
    `Comp.g3short` closure via bit-exposure Freedman concentration. -/

set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false
set_option maxHeartbeats 1200000

open GridLineSupports RawNibbleProcess RawNibbleLaw NibbleClockWeights NibbleDirectionSupports
open CertificateScheduleSetup NibbleConcreteInstantiation NibbleConcreteG1G2G3G4Defs
open CertificateLeafPartition CertificateRectangleSchedule NibblePlanBounds
open NibbleGammaEventOne NibbleMedInputs NibbleClosuresG2Conflict
open NibbleCertifiedLongExposure NibbleCertifiedLineLoad
open NibbleConcreteEventOneClosure NibbleConcreteG2Closure
open NibbleG4FirstFailure NibbleFirstFailureUnion
open NibbleAggregateClosure NibbleAggregatePlanClosure NibbleReachableExpectation
open NibbleAsymptoticRates NibbleReplayHistory NibbleMedLineGamma NibbleG1aEventOne
open NibbleCertifiedG4MedClosure NibbleG1G2OverlapClosure NibbleYovG2LineClosure
open NibbleLongHarmonicObservables NibbleClockHorizonClosure NibbleShortSurvivalClosure
open NibblePhiBounds NibbleMedDirectionBudget
open NibbleG4RoundDrift NibbleG4PredictableStep NibbleG4CertifiedRoundDrift
open NibbleG4FreedmanRates NibbleFreedmanFirstFailure NibbleCqClosure
open NibbleBitExposure NibbleBitRoundLaw NibbleBitCentering
open NibbleGammaSystem NibbleGammaPairBounds NibbleReplayBridge NibbleRoundDriftProbability
open NibbleP1DirectionSplit NibbleRound0Codegree
open NibbleCertifiedActiveCountClosure NibbleG3shortClosure
open PrimitiveLineDivisors PrimitiveLineHarmonic GridCodegreeGrouping
open SubPoissonDominance SubPoissonMomentClosures
open Bench.Tier1ODE NoThreeInLine.HarmonicLine Filter
open scoped BigOperators Classical Topology

open NibbleG3shortFreedman

namespace NibbleG3shortBitExposure

private noncomputable abbrev sc₀ (n : ℕ) : Schedule := certifiedSchedule cutoff0 eta0 n

private noncomputable abbrev R₀ (n : ℕ) : ℕ := certifiedRounds eta0 n

attribute [local irreducible] certifiedSchedule
attribute [local irreducible] orderedPieces fullLeaves StaticDensityCertificate.matrix
attribute [local irreducible] stages subdividedStages shortDirections

section BitExposureHelpers

private theorem roundExposurePath_eq_of_prefix_agree (sc : Schedule) {k : ℕ}
    (order : Fin k ≃ sc.grid) (hk : 0 < k)
    (active : ℕ → ExposureState sc → Bool) (score : ℕ → State → (sc.grid → Bool) → ℝ)
    (q : ℕ) (st : ExposureState sc) (x y : sc.grid → Bool) {j : ℕ} (hj : j ≤ k)
    (hagree : ∀ u ∈ prefixSet order j, x u = y u) :
    roundExposurePath sc order hk active score q st x j =
      roundExposurePath sc order hk active score q st y j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hjk : j < k := by omega
    have hm : (k * q + j) % k = j := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hjk]
    have hpre : ∀ u ∈ prefixSet order j, x u = y u := fun u hu => by
      apply hagree u
      rw [prefix_succ order hjk]
      exact Finset.mem_insert_of_mem hu
    have hi : x (order ⟨j, hjk⟩) = y (order ⟨j, hjk⟩) := by
      apply hagree
      rw [prefix_succ order hjk]
      exact Finset.mem_insert_self _ _
    simp only [roundExposurePath]
    rw [ih hjk.le hpre]
    unfold bitAdvance
    have hcoord : NibbleBitExposure.coordinate order hk (k * q + j) = order ⟨j, hjk⟩ := by
      simp [NibbleBitExposure.coordinate, hm]
    simp only [hcoord, hi]

private theorem bitAdvance_eq_of_coord_eq (sc : Schedule) {k : ℕ}
    (order : Fin k ≃ sc.grid) (hk : 0 < k)
    (active : ℕ → ExposureState sc → Bool) (score : ℕ → State → (sc.grid → Bool) → ℝ)
    (t : ℕ) (st : ExposureState sc) (x y : sc.grid → Bool)
    (h : x (NibbleBitExposure.coordinate order hk t) = y (NibbleBitExposure.coordinate order hk t)) :
    bitAdvance sc order hk active score t st x = bitAdvance sc order hk active score t st y := by
  unfold bitAdvance
  simp only [h]

private theorem bitReachable_within_round (sc : Schedule) {k : ℕ}
    (order : Fin k ≃ sc.grid) (hk : 0 < k)
    (active : ℕ → ExposureState sc → Bool) (score : ℕ → State → (sc.grid → Bool) → ℝ)
    (hinc : ∀ r, 0 ≤ sc.increment r) (hshort : ∀ r v, 0 ≤ sc.shortSurvival r v)
    (q r_rem m j : ℕ) (hjm : j + m = k) (st : ExposureState sc)
    (x_pref : sc.grid → Bool) (out : ExposureState sc)
    (hr : bitReachable sc order hk active score (m + r_rem) (k * q + j)
      (roundExposurePath sc order hk active score q st x_pref j) out) :
    ∃ x : sc.grid → Bool,
      (∀ u ∈ prefixSet order j, x u = x_pref u) ∧
      (∀ u, u ∉ prefixSet order j → 0 < PrefixBernoulli.weight (roundProbs sc q st.state u) (x u)) ∧
      bitReachable sc order hk active score r_rem (k * (q + 1))
        (roundExposurePath sc order hk active score q st x k) out := by
  induction m generalizing j x_pref with
  | zero =>
    have hjk : j = k := by omega
    subst hjk
    refine ⟨x_pref, fun _ _ => rfl, fun u hu => ?_, ?_⟩
    · exfalso; exact hu (by simp [prefix_full])
    · simpa only [Nat.zero_add, Nat.mul_succ] using hr
  | succ m ih =>
    have hjk : j < k := by omega
    have hdiv : (k * q + j) / k = q := by rw [Nat.mul_add_div hk, Nat.div_eq_of_lt hjk, Nat.add_zero]
    have hmod : (k * q + j) % k = j := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hjk]
    rw [Nat.succ_add] at hr
    obtain ⟨x_step, hlaw, hrest⟩ := hr
    let i : sc.grid := order ⟨j, hjk⟩
    have hi_not : i ∉ prefixSet order j := by simp [i, prefixSet]
    have hcoord : NibbleBitExposure.coordinate order hk (k * q + j) = i := by
      simp [NibbleBitExposure.coordinate, hmod, i]
    let x_pref' : sc.grid → Bool := Function.update x_pref i (x_step i)
    have hpath_eq : roundExposurePath sc order hk active score q st x_pref' j =
        roundExposurePath sc order hk active score q st x_pref j := by
      apply roundExposurePath_eq_of_prefix_agree sc order hk active score q st x_pref' x_pref hjk.le
      intro u hu
      have hui : u ≠ i := fun h => hi_not (h ▸ hu)
      exact Function.update_of_ne hui _ _
    have hadv_eq : bitAdvance sc order hk active score (k * q + j)
        (roundExposurePath sc order hk active score q st x_pref j) x_step =
        roundExposurePath sc order hk active score q st x_pref' (j + 1) := by
      rw [← hpath_eq]
      simp only [roundExposurePath]
      apply bitAdvance_eq_of_coord_eq
      simp [hcoord, x_pref']
    have hw_pos : 0 < PrefixBernoulli.weight (roundProbs sc q st.state i) (x_step i) := by
      have hst_state : (roundExposurePath sc order hk active score q st x_pref j).state = st.state := by
        have haux : ∀ j' ≤ j,
            (roundExposurePath sc order hk active score q st x_pref j').state = st.state := by
          intro j' hj'
          induction j' with
          | zero => rfl
          | succ j0 ih0 =>
            have hj0k : j0 + 1 < k := by omega
            have hm0 : (k * q + j0) % k = j0 := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            simp only [roundExposurePath, bitAdvance, hm0, show j0 + 1 ≠ k by omega, ite_false]
            exact ih0 (by omega)
        exact haux j le_rfl
      have hbl : bitLaw sc order (k * q + j)
          (roundExposurePath sc order hk active score q st x_pref j) x_step =
          PrefixBernoulli.kernel (roundProbs sc q st.state) (prefixSet order j)
            (roundExposurePath sc order hk active score q st x_pref j).bits x_step := by
        unfold bitLaw revealed prefixSet
        rw [hdiv, hmod, hst_state]
      rw [hbl] at hlaw
      unfold PrefixBernoulli.kernel at hlaw
      have hfac_nn : ∀ u : sc.grid, 0 ≤ PrefixBernoulli.coordinate (roundProbs sc q st.state)
          (prefixSet order j) (roundExposurePath sc order hk active score q st x_pref j).bits u (x_step u) := by
        intro u
        unfold PrefixBernoulli.coordinate
        split_ifs
        · exact zero_le_one
        · exact le_rfl
        · cases x_step u
          · exact sub_nonneg.mpr (roundProbs_le_one sc q st.state u)
          · exact roundProbs_nonneg sc q st.state (hinc q) (hshort q) st.nonneg u
      have hne0 : PrefixBernoulli.coordinate (roundProbs sc q st.state)
          (prefixSet order j) (roundExposurePath sc order hk active score q st x_pref j).bits i (x_step i) ≠ 0 := by
        intro h0
        have hp0 : (∏ u : sc.grid, PrefixBernoulli.coordinate (roundProbs sc q st.state)
            (prefixSet order j) (roundExposurePath sc order hk active score q st x_pref j).bits u (x_step u)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) h0
        linarith
      have hpos_c : 0 < PrefixBernoulli.coordinate (roundProbs sc q st.state)
          (prefixSet order j) (roundExposurePath sc order hk active score q st x_pref j).bits i (x_step i) :=
        lt_of_le_of_ne (hfac_nn i) hne0.symm
      simpa [PrefixBernoulli.coordinate, hi_not] using hpos_c
    rw [hadv_eq, show k * q + j + 1 = k * q + (j + 1) by omega] at hrest
    obtain ⟨x, hx_agree, hx_pos, hx_reach⟩ := ih (j + 1) (by omega) x_pref' hrest
    refine ⟨x, ?_, ?_, hx_reach⟩
    · intro u hu
      have hu' : u ∈ prefixSet order (j + 1) := by
        rw [prefix_succ order hjk]; exact Finset.mem_insert_of_mem hu
      have hui : u ≠ i := fun h => hi_not (h ▸ hu)
      rw [hx_agree u hu']
      exact Function.update_of_ne hui _ _
    · intro u hu
      by_cases hui : u = i
      · rw [hui]
        have hu' : i ∈ prefixSet order (j + 1) := by
          rw [prefix_succ order hjk]; exact Finset.mem_insert_self _ _
        rw [hx_agree i hu']
        simpa [x_pref'] using hw_pos
      · apply hx_pos u
        rw [prefix_succ order hjk]
        simp [hu, hui, i]

private theorem bitReachable_one_round (sc : Schedule) {k : ℕ}
    (order : Fin k ≃ sc.grid) (hk : 0 < k)
    (active : ℕ → ExposureState sc → Bool) (score : ℕ → State → (sc.grid → Bool) → ℝ)
    (hinc : ∀ r, 0 ≤ sc.increment r) (hshort : ∀ r v, 0 ≤ sc.shortSurvival r v)
    (q R : ℕ) (st out : ExposureState sc)
    (hr : bitReachable sc order hk active score (k * (R + 1)) (k * q) st out) :
    ∃ x : sc.grid → Bool, 0 < roundLaw sc q st.state x ∧
      bitReachable sc order hk active score (k * R) (k * (q + 1))
        (roundExposurePath sc order hk active score q st x k) out := by
  have hr' : bitReachable sc order hk active score (k + k * R) (k * q + 0)
      (roundExposurePath sc order hk active score q st (fun _ => false) 0) out := by
    simpa only [Nat.mul_succ, Nat.add_comm, Nat.add_zero, roundExposurePath] using hr
  obtain ⟨x, _, hx_pos, hx_reach⟩ :=
    bitReachable_within_round sc order hk active score hinc hshort q (k * R) k 0 (Nat.zero_add k)
      st (fun _ => false) out hr'
  refine ⟨x, ?_, hx_reach⟩
  rw [roundLaw_eq_law]
  unfold PrefixBernoulli.law
  refine Finset.prod_pos fun u _ => ?_
  exact hx_pos u (by simp [prefixSet])

theorem bitReachable_multi_round (sc : Schedule) {k : ℕ}
    (order : Fin k ≃ sc.grid) (hk : 0 < k)
    (active : ℕ → ExposureState sc → Bool) (score : ℕ → State → (sc.grid → Bool) → ℝ)
    (hinc : ∀ r, 0 ≤ sc.increment r) (hshort : ∀ r v, 0 ≤ sc.shortSurvival r v)
    (R : ℕ) (out : ExposureState sc)
    (hr : bitReachable sc order hk active score (k * R) 0 (initialExposure sc) out) :
    ∃ (bits : ℕ → sc.grid → Bool) (expSt : ℕ → ExposureState sc),
      expSt 0 = initialExposure sc ∧
      expSt R = out ∧
      (∀ q < R, expSt (q + 1) = roundExposurePath sc order hk active score q (expSt q) (bits q) k) ∧
      (∀ q < R, 0 < roundLaw sc q (expSt q).state (bits q)) ∧
      (∀ q ≤ R, (expSt q).state = run sc (decode out.state) q) ∧
      (∀ q ≤ R, Reachable sc q 0 initial (expSt q).state) := by
  have hgen : ∀ (q R : ℕ) (st : ExposureState sc),
      bitReachable sc order hk active score (k * R) (k * q) st out →
      ∃ (bits : ℕ → sc.grid → Bool) (expSt : ℕ → ExposureState sc),
        expSt q = st ∧
        expSt (q + R) = out ∧
        (∀ r, q ≤ r → r < q + R →
          expSt (r + 1) = roundExposurePath sc order hk active score r (expSt r) (bits r) k) ∧
        (∀ r, q ≤ r → r < q + R → 0 < roundLaw sc r (expSt r).state (bits r)) := by
    intro q R
    induction R generalizing q with
    | zero =>
      intro st h0
      simp only [Nat.mul_zero, bitReachable] at h0
      exact ⟨fun _ _ => false, fun _ => st, rfl, h0.symm, fun _ h1 h2 => by omega,
        fun _ h1 h2 => by omega⟩
    | succ R ih =>
      intro st hstep
      obtain ⟨x, hlaw, hrest⟩ :=
        bitReachable_one_round sc order hk active score hinc hshort q R st out hstep
      obtain ⟨bits', expSt', hstart', hend', hnext', hlaw'⟩ :=
        ih (q + 1) (roundExposurePath sc order hk active score q st x k) hrest
      refine ⟨fun r => if r = q then x else bits' r,
        fun r => if r = q then st else expSt' r,
        by simp, by dsimp only; rw [ite_eq_right (by omega), show q + (R + 1) = q + 1 + R by omega]; exact hend',
        ?_, ?_⟩
      · intro r hr1 hr2
        by_cases hrq : r = q
        · subst hrq
          simp only [show r + 1 ≠ r by omega, ite_false, ite_true]
          exact hstart'
        · have hr1' : q + 1 ≤ r := by omega
          have hr2' : r < q + 1 + R := by omega
          simp only [show r + 1 ≠ q by omega, hrq, ite_false]
          exact hnext' r hr1' hr2'
      · intro r hr1 hr2
        by_cases hrq : r = q
        · subst hrq; simpa using hlaw
        · simp only [hrq, ite_false]
          exact hlaw' r (by omega) (by omega)
  obtain ⟨bits, expSt, h0, hR, hnext, hlaw⟩ := hgen 0 R (initialExposure sc) (by simpa using hr)
  simp only [Nat.zero_add] at hR hnext hlaw
  have hrun_eq : ∀ q ≤ R, (expSt q).state = run sc (fun r v => liftBits sc.grid (bits r) v) q := by
    intro q hq
    induction q with
    | zero => rw [h0]; rfl
    | succ q ih =>
      rw [hnext q (Nat.zero_le _) hq, roundExposurePath_state, ih (Nat.le_of_lt hq)]
      rfl
  have hreach : ∀ q ≤ R, Reachable sc q 0 initial (expSt q).state := by
    intro q hq
    have haux : ∀ m (hm : m ≤ q), Reachable sc m (q - m) (expSt (q - m)).state (expSt q).state := by
      intro m
      induction m with
      | zero => intro _; simp [Reachable]
      | succ m ih =>
        intro hm
        have hlt : q - (m + 1) < R := by omega
        refine ⟨bits (q - (m + 1)), hlaw (q - (m + 1)) (Nat.zero_le _) hlt, ?_⟩
        have hst_eq : transition sc (q - (m + 1)) (expSt (q - (m + 1))).state (bits (q - (m + 1))) =
            (expSt (q - m)).state := by
          have hidx : q - (m + 1) + 1 = q - m := by omega
          rw [← hidx, hnext (q - (m + 1)) (Nat.zero_le _) hlt, roundExposurePath_state]
        rw [hst_eq, show q - (m + 1) + 1 = q - m by omega]
        exact ih (by omega)
    have := haux q le_rfl
    simpa [h0, initialExposure] using this
  have hreplay : ∀ q ≤ R, (expSt q).state = run sc (decode out.state) q := by
    intro q hq
    have hout_eq : out.state = run sc (fun r v => liftBits sc.grid (bits r) v) R := by
      rw [← hR]; exact hrun_eq R le_rfl
    rw [hrun_eq q hq, hout_eq,
      NibbleReplayHistory.replay_eq sc (fun r v => liftBits sc.grid (bits r) v) hq]
  exact ⟨bits, expSt, h0, by simpa using hR, fun q hq => hnext q (Nat.zero_le _) (by omega),
    fun q hq => hlaw q (Nat.zero_le _) (by omega), hreplay, hreach⟩

theorem roundExposurePath_frozen (sc : Schedule) {k : ℕ}
    (order : Fin k ≃ sc.grid) (hk : 0 < k)
    (active : ℕ → ExposureState sc → Bool) (score : ℕ → State → (sc.grid → Bool) → ℝ)
    (q : ℕ) (st : ExposureState sc) (x : sc.grid → Bool)
    (hinactive : ∀ j < k, active (k * q + j) (roundExposurePath sc order hk active score q st x j) = false) :
    (roundExposurePath sc order hk active score q st x k).value = st.value ∧
      (roundExposurePath sc order hk active score q st x k).variation = st.variation := by
  have hgen : ∀ m ≤ k,
      (roundExposurePath sc order hk active score q st x m).value = st.value ∧
        (roundExposurePath sc order hk active score q st x m).variation = st.variation := by
    intro m
    induction m with
    | zero => intro _; exact ⟨rfl, rfl⟩
    | succ m ih =>
      intro hm
      have hmk : m < k := by omega
      obtain ⟨hv, hvar⟩ := ih (Nat.le_of_lt hmk)
      have ha : active (k * q + m) (roundExposurePath sc order hk active score q st x m) = false :=
        hinactive m hmk
      constructor
      · change (bitAdvance sc order hk active score (k * q + m)
          (roundExposurePath sc order hk active score q st x m) x).value = st.value
        simp [bitAdvance, ha, BernoulliVariance.increment, hv]
      · change (bitAdvance sc order hk active score (k * q + m)
          (roundExposurePath sc order hk active score q st x m) x).variation = st.variation
        simp [bitAdvance, ha, hvar]
  exact hgen k le_rfl

private theorem transition_longSurvival_eq (sc : Schedule) (r : ℕ) (st : State)
    (x y : sc.grid → Bool) :
    (transition sc r st x).longSurvival = (transition sc r st y).longSurvival := rfl

private theorem transition_raw_update_of_not_mem (sc : Schedule) (r : ℕ) (st : State)
    (y : sc.grid → Bool) (z : sc.grid) (hz : z.val ∉ candidates sc r st) :
    transition sc r st (Function.update y z true) =
      transition sc r st (Function.update y z false) := by
  have hdrawn : drawn sc r st (liftBits sc.grid (Function.update y z true)) =
      drawn sc r st (liftBits sc.grid (Function.update y z false)) := by
    ext u
    simp only [drawn, Finset.mem_filter]
    constructor <;> rintro ⟨huC, huB⟩
    · have huz : u ≠ z.val := fun h => hz (h ▸ huC)
      refine ⟨huC, ?_⟩
      have huG : u ∈ sc.grid := ((mem_candidates_iff _ _ _ _).mp huC).1
      rw [liftBits, dif_pos huG] at huB ⊢
      have hne : (⟨u, huG⟩ : sc.grid) ≠ z := fun h => huz (congrArg Subtype.val h)
      rwa [Function.update_of_ne hne] at huB ⊢
    · have huz : u ≠ z.val := fun h => hz (h ▸ huC)
      refine ⟨huC, ?_⟩
      have huG : u ∈ sc.grid := ((mem_candidates_iff _ _ _ _).mp huC).1
      rw [liftBits, dif_pos huG] at huB ⊢
      have hne : (⟨u, huG⟩ : sc.grid) ≠ z := fun h => huz (congrArg Subtype.val h)
      rwa [Function.update_of_ne hne] at huB ⊢
  unfold transition advance
  simp only [hdrawn]

private theorem transition_raw_update_of_mem (sc : Schedule) (r : ℕ) (st : State)
    (y : sc.grid → Bool) (z : sc.grid) (hz : z.val ∈ candidates sc r st) :
    (transition sc r st (Function.update y z true)).raw =
      insert z.val (transition sc r st (Function.update y z false)).raw := by
  ext u
  simp only [transition, advance, Finset.mem_union, Finset.mem_insert, drawn, Finset.mem_filter]
  by_cases huz : u = z.val
  · subst huz
    simp [hz, liftBits_at]
  · constructor
    · rintro (huR | ⟨huC, huB⟩)
      · exact Or.inr (Or.inl huR)
      · right; right
        refine ⟨huC, ?_⟩
        have huG : u ∈ sc.grid := ((mem_candidates_iff _ _ _ _).mp huC).1
        rw [liftBits, dif_pos huG] at huB ⊢
        have hne : (⟨u, huG⟩ : sc.grid) ≠ z := fun h => huz (congrArg Subtype.val h)
        rwa [Function.update_of_ne hne] at huB ⊢
    · rintro (h | huR | ⟨huC, huB⟩)
      · exact absurd h huz
      · exact Or.inl huR
      · right
        refine ⟨huC, ?_⟩
        have huG : u ∈ sc.grid := ((mem_candidates_iff _ _ _ _).mp huC).1
        rw [liftBits, dif_pos huG] at huB ⊢
        have hne : (⟨u, huG⟩ : sc.grid) ≠ z := fun h => huz (congrArg Subtype.val h)
        rwa [Function.update_of_ne hne] at huB ⊢

theorem eq_of_mem_shortDirections_detFromLine {d d' w z : Point}
    (hd : d ∈ shortDirections cutoff0) (hd' : d' ∈ shortDirections cutoff0)
    (hwz : z ≠ w) (h1 : detFromLine w d z = 0) (h2 : detFromLine w d' z = 0) :
    d = d' := by
  obtain ⟨_, hprim, hor⟩ := mem_shortDirections_iff.mp hd
  obtain ⟨_, hprim', hor'⟩ := mem_shortDirections_iff.mp hd'
  have h1' : d.1 * (z.2 - w.2) = d.2 * (z.1 - w.1) := by unfold detFromLine at h1; linarith
  have h2' : d'.1 * (z.2 - w.2) = d'.2 * (z.1 - w.1) := by unfold detFromLine at h2; linarith
  have hcross : d.1 * d'.2 = d.2 * d'.1 := by
    have ha : (z.1 - w.1) * (d.1 * d'.2 - d.2 * d'.1) = 0 := by
      linear_combination d'.1 * h1' - d.1 * h2'
    have hb : (z.2 - w.2) * (d.1 * d'.2 - d.2 * d'.1) = 0 := by
      linear_combination d'.2 * h1' - d.2 * h2'
    rcases mul_eq_zero.mp ha with hzx | hc
    · rcases mul_eq_zero.mp hb with hzy | hc
      · exfalso; apply hwz; ext <;> omega
      · linarith
    · linarith
  have hcop1 : Int.gcd d.1 d.2 = 1 := hprim
  have hcop2 : Int.gcd d'.1 d'.2 = 1 := hprim'
  have hnat_eq : d.1.natAbs = d'.1.natAbs ∧ d.2.natAbs = d'.2.natAbs := by
    have hmul : d.1.natAbs * d'.2.natAbs = d.2.natAbs * d'.1.natAbs := by
      have := congrArg Int.natAbs hcross
      simpa [Int.natAbs_mul] using this
    have hc1 : Nat.Coprime d.1.natAbs d.2.natAbs := hcop1
    have hc2 : Nat.Coprime d'.1.natAbs d'.2.natAbs := hcop2
    have h1d : d.1.natAbs ∣ d'.1.natAbs := hc1.dvd_of_dvd_mul_left ⟨d'.2.natAbs, by linarith⟩
    have h2d : d'.1.natAbs ∣ d.1.natAbs := hc2.dvd_of_dvd_mul_left ⟨d.2.natAbs, by linarith⟩
    have hx : d.1.natAbs = d'.1.natAbs := Nat.dvd_antisymm h1d h2d
    have h3d : d.2.natAbs ∣ d'.2.natAbs := hc1.symm.dvd_of_dvd_mul_left ⟨d'.1.natAbs, by linarith⟩
    have h4d : d'.2.natAbs ∣ d.2.natAbs := hc2.symm.dvd_of_dvd_mul_left ⟨d.1.natAbs, by linarith⟩
    exact ⟨hx, Nat.dvd_antisymm h3d h4d⟩
  rcases hor with hx1 | rfl <;> rcases hor' with hx1' | rfl
  · have h1eq : d.1 = d'.1 := by omega
    have h2eq : d.2 = d'.2 := mul_left_cancel₀ (by omega : d.1 ≠ 0) (by rw [← h1eq] at hcross; linarith)
    exact Prod.ext h1eq h2eq
  · exfalso; simp at hnat_eq; omega
  · exfalso; simp at hnat_eq; omega
  · rfl

theorem eq_of_detFromLine_two {v d z w1 w2 : Point}
    (hz_off : detFromLine v d z ≠ 0)
    (hw1 : detFromLine v d w1 = 0) (hw2 : detFromLine v d w2 = 0)
    {u : Point} (h1 : det w1 z u = 0) (h2 : det w2 z u = 0) (huz : u ≠ z) :
    w1 = w2 := by
  by_contra hne
  have hcol : det w1 w2 z = 0 := by
    have h1' : det z u w1 = 0 := by unfold det at h1 ⊢; linarith
    have h2' : det z u w2 = 0 := by unfold det at h2 ⊢; linarith
    have hu1 : (u.1 - z.1) * (w1.2 - z.2) = (u.2 - z.2) * (w1.1 - z.1) := by
      unfold det at h1'; linarith
    have hu2 : (u.1 - z.1) * (w2.2 - z.2) = (u.2 - z.2) * (w2.1 - z.1) := by
      unfold det at h2'; linarith
    unfold det
    have hax : (u.1 - z.1) * ((w2.1 - w1.1) * (z.2 - w1.2) - (w2.2 - w1.2) * (z.1 - w1.1)) = 0 := by
      linear_combination -(w2.1 - z.1) * hu1 + (w1.1 - z.1) * hu2
    have hay : (u.2 - z.2) * ((w2.1 - w1.1) * (z.2 - w1.2) - (w2.2 - w1.2) * (z.1 - w1.1)) = 0 := by
      linear_combination -(w2.2 - z.2) * hu1 + (w1.2 - z.2) * hu2
    rcases mul_eq_zero.mp hax with hux | hc
    · rcases mul_eq_zero.mp hay with huy | hc
      · exfalso; apply huz; ext <;> omega
      · exact hc
    · exact hc
  have hd_ne : d ≠ (0, 0) := by intro h0; rw [h0] at hz_off; simp [detFromLine] at hz_off
  have hzd : detFromLine v d z = 0 := by
    have hw12 : detFromLine w1 d w2 = 0 := by
      unfold detFromLine at hw1 hw2 ⊢; linarith
    have hz_w1 := (det_eq_zero_iff_detFromLine_eq_zero hd_ne (Ne.symm hne) hw12 z).mp hcol
    unfold detFromLine at hw1 hz_w1 ⊢; linarith
  exact hz_off hzd

end BitExposureHelpers

section BitExposureMartingale

noncomputable def compStepRatio : ℝ :=
  (1 / 2) * (Real.exp (-UShort)) ^ (shortDirections cutoff0).card

theorem compStepRatio_pos : 0 < compStepRatio := by
  unfold compStepRatio
  exact mul_pos (by norm_num) (pow_pos (Real.exp_pos _) _)

private theorem shortWeight_step_ge_ratio {n r : ℕ} (hcut : cutoff0 ≤ n) (w : Point) :
    (Real.exp (-UShort)) ^ (shortDirections cutoff0).card *
        shortWeight (certifiedPlan cutoff0 eta0 n) r w ≤
      shortWeight (certifiedPlan cutoff0 eta0 n) (r + 1) w := by
  let plan := certifiedPlan cutoff0 eta0 n
  have hcut_eq : plan.cutoff = cutoff0 := certifiedPlan_cutoff n
  have hle1 : shortWeight plan r w ≤ 1 := by
    unfold shortWeight
    calc
      ∏ d ∈ shortDirections plan.cutoff, Bench.Tier1ODE.psi (clock (load plan w d r))
        ≤ ∏ _d ∈ shortDirections plan.cutoff, (1 : ℝ) :=
          Finset.prod_le_prod₀ (fun d _ => (psi_pos (clock_nonneg _)).le)
            (fun d _ => psi_le_one (clock_nonneg _))
      _ = 1 := Finset.prod_const_one
  have hge : (Real.exp (-UShort)) ^ (shortDirections cutoff0).card ≤ shortWeight plan (r + 1) w := by
    unfold shortWeight
    rw [hcut_eq, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun d hd => ?_
    obtain ⟨hsize, hprim, hor⟩ := mem_shortDirections_iff.mp hd
    have hU := certifiedPlan_clock_le_U (t := r + 1) hcut w d hsize hprim hor
    have h0 := clock_nonneg (load plan w d (r + 1))
    calc
      Real.exp (-UShort) ≤ Real.exp (-(clock (load plan w d (r + 1)))) :=
        Real.exp_le_exp.mpr (neg_le_neg hU)
      _ ≤ Bench.Tier1ODE.psi (clock (load plan w d (r + 1))) := by
        unfold Bench.Tier1ODE.psi
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (show 1 ≤ 1 + clock (load plan w d (r + 1)) by linarith) (Real.exp_nonneg _)
  have hnn : 0 ≤ (Real.exp (-UShort)) ^ (shortDirections cutoff0).card :=
    pow_nonneg (Real.exp_nonneg _) _
  calc
    (Real.exp (-UShort)) ^ (shortDirections cutoff0).card * shortWeight plan r w
      ≤ (Real.exp (-UShort)) ^ (shortDirections cutoff0).card * 1 :=
        mul_le_mul_of_nonneg_left hle1 hnn
    _ = (Real.exp (-UShort)) ^ (shortDirections cutoff0).card := mul_one _
    _ ≤ shortWeight plan (r + 1) w := hge

theorem compensator_step_ge_ratio {n r : ℕ} (hcut : cutoff0 ≤ n) (st : State)
    (y : (sc₀ n).grid → Bool) (w : Point)
    (hlong_nn : 0 ≤ st.longSurvival w)
    (hR : 1 / 2 ≤ longRatio (certifiedPlan cutoff0 eta0 n) r st w) :
    compStepRatio * compensator (sc₀ n) r st w ≤
      compensator (sc₀ n) (r + 1) (transition (sc₀ n) r st y) w := by
  let plan := certifiedPlan cutoff0 eta0 n
  have hsc : schedule plan = sc₀ n := NibbleMedLineGamma.schedule_certifiedPlan_eq n
  have hlong_eq : (transition (sc₀ n) r st y).longSurvival w =
      st.longSurvival w * longRatio plan r st w := by
    change st.longSurvival w * ∏ u ∈ longBlockers (sc₀ n) r st w, (1 - sampling (sc₀ n) r st u) =
      st.longSurvival w * NibbleOverlapFactors.survivalProduct
        (fun z => sampling (schedule plan) r st z.val)
        (liftGrid (schedule plan).grid (longBlockers (schedule plan) r st w))
    rw [hsc]
    congr 1
    unfold NibbleOverlapFactors.survivalProduct
    have hsub : longBlockers (sc₀ n) r st w ⊆ (sc₀ n).grid := fun u hu =>
      ((mem_candidates_iff _ _ _ _).mp (Finset.mem_filter.mp hu).1).1
    symm
    exact Finset.prod_bij (fun z _ => z.val)
      (fun z hz => (mem_liftGrid _ _ z).mp hz)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun u hu => ⟨⟨u, hsub hu⟩, (mem_liftGrid _ _ _).mpr hu, rfl⟩)
      (fun _ _ => rfl)
  have hs_step := shortWeight_step_ge_ratio (r := r) hcut w
  have hl_step : (1 / 2) * st.longSurvival w ≤ (transition (sc₀ n) r st y).longSurvival w := by
    rw [hlong_eq]
    have := mul_le_mul_of_nonneg_left hR hlong_nn
    linarith
  have hcomp_eq : ∀ q s, compensator (sc₀ n) q s w = shortWeight plan q w * s.longSurvival w := by
    intro q s; rw [← hsc]; unfold compensator; rw [schedule_shortSurvival_eq]
  rw [hcomp_eq r st, hcomp_eq (r + 1) (transition (sc₀ n) r st y)]
  unfold compStepRatio
  have h1 : 0 ≤ (Real.exp (-UShort)) ^ (shortDirections cutoff0).card * shortWeight plan r w :=
    mul_nonneg (pow_nonneg (Real.exp_nonneg _) _) (shortWeight_pos plan r w).le
  have h2 : 0 ≤ (1 / 2 : ℝ) * st.longSurvival w := mul_nonneg (by norm_num) hlong_nn
  calc
    (1 / 2) * (Real.exp (-UShort)) ^ (shortDirections cutoff0).card *
        (shortWeight plan r w * st.longSurvival w)
      = ((Real.exp (-UShort)) ^ (shortDirections cutoff0).card * shortWeight plan r w) *
          ((1 / 2) * st.longSurvival w) := by
            generalize (Real.exp (-UShort)) ^ (shortDirections cutoff0).card = pE
            ring
    _ ≤ shortWeight plan (r + 1) w * (transition (sc₀ n) r st y).longSurvival w :=
        mul_le_mul hs_step hl_step h2 (shortWeight_pos plan (r + 1) w).le

theorem compensator_ge_of_goodPrefix_active :
    ∀ᶠ n : ℕ in atTop, ∀ r < R₀ n, ∀ st,
      Reachable (sc₀ n) r 0 initial st →
      ((r = 0 ∧ st = initial) ∨ P n r st) →
      GoodPrefix (sc₀ n) (P n) r st →
      ∀ w ∈ activeVertices n r,
        (n : ℝ) ^ (-((249 : ℝ) / 250) - eta0 / 10) ≤ compensator (sc₀ n) r st w := by
  filter_upwards [NibbleCertifiedG4Active.eventually_certified_compensator_lower floorBound_nonneg,
    eventually_ge_atTop (1 : ℕ)] with n hbound hn1
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  intro r hr st hreach hst hgp w hw
  rcases hst with ⟨rfl, rfl⟩ | hP
  · have hcomp1 : compensator (sc₀ n) 0 initial w = 1 := by
      rw [show sc₀ n = schedule (certifiedPlan cutoff0 eta0 n) from (NibbleMedLineGamma.schedule_certifiedPlan_eq n).symm]
      exact NibbleClockWeights.schedule_compensator_initial (certifiedPlan cutoff0 eta0 n) w
    rw [hcomp1]
    exact Real.rpow_le_one_of_one_le_of_nonpos hnR (by norm_num [eta0])
  · have hh : ∀ j < r, ∀ u ∈ candidates (sc₀ n) j (run (sc₀ n) (decode st) j),
        (n : ℝ) ^ (-((249 : ℝ) / 250) - eta0 / 10) ≤
          compensator (sc₀ n) j (run (sc₀ n) (decode st) j) u := by
      intro j hj u hu
      cases j with
      | zero => exact (activeCompensatedCount_initial n hnR).2.2 u hu
      | succ j =>
        have hPj : P n (j + 1) (run (sc₀ n) (decode st) (j + 1)) := hgp j (by omega)
        exact (P_p0 hPj).2.2 u hu
    have hexp := P_g4 hP w hw
    have hz := hbound r (decode st) w hh hexp.1 hexp.2
    rwa [reachable_replay (sc₀ n) r st hreach] at hz

theorem inv_side_comp_le_rpow {n : ℕ} (hn1 : 1 ≤ n) {c : ℝ}
    (hc : (n : ℝ) ^ (-((249 : ℝ) / 250) - eta0 / 10) ≤ c) :
    1 / ((n : ℝ) * c) ≤ (n : ℝ) ^ (-(39 : ℝ) / 10 * eta0) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hc_pos : 0 < c := (Real.rpow_pos_of_pos hn_pos _).trans_le hc
  rw [div_le_iff₀ (mul_pos hn_pos hc_pos)]
  calc
    (1 : ℝ) = (n : ℝ) ^ (0 : ℝ) := (Real.rpow_zero _).symm
    _ = (n : ℝ) ^ (-(39 : ℝ) / 10 * eta0) * ((n : ℝ) ^ (1 : ℝ) *
          (n : ℝ) ^ (-((249 : ℝ) / 250) - eta0 / 10)) := by
        rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
        congr 1; norm_num [eta0]
    _ = (n : ℝ) ^ (-(39 : ℝ) / 10 * eta0) * ((n : ℝ) *
          (n : ℝ) ^ (-((249 : ℝ) / 250) - eta0 / 10)) := by rw [Real.rpow_one]
    _ ≤ (n : ℝ) ^ (-(39 : ℝ) / 10 * eta0) * ((n : ℝ) * c) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc hn_pos.le)
          (Real.rpow_nonneg hn_pos.le _)

theorem shortLineObservable_flip_le {n r m : ℕ} (hcut : cutoff0 ≤ n) (hrm : r < m)
    (st : State) (v d : Point) (hd : d ∈ shortDirections cutoff0)
    (hlong_p : ∀ w, 0 < st.longSurvival w)
    (y : (sc₀ n).grid → Bool) (z : (sc₀ n).grid) :
    let plan := certifiedPlan cutoff0 eta0 n
    let s0 := transition (sc₀ n) r st (Function.update y z false)
    let s1 := transition (sc₀ n) r st (Function.update y z true)
    |shortLineObservable plan (r + 1) m s1 v d -
      shortLineObservable plan (r + 1) m s0 v d| ≤
      if z.val ∈ candidates (sc₀ n) r st then
        ∑ w ∈ lineVertices (plan.grid ∩ plan.rectangle m) v d,
          if IsOpenExceptLine v d (st.raw : Set Point) w then
            (certifiedVertexCap / ((plan.side : ℝ) * compensator (sc₀ n) (r + 1) s0 w)) *
              (if w = z.val then (1 : ℝ)
               else if detFromLine v d z.val ≠ 0 ∧
                  ((∃ d' ∈ (shortDirections cutoff0).erase d, detFromLine w d' z.val = 0) ∨
                   (∃ u ∈ st.raw, u ≠ z.val ∧ det w z.val u = 0) ∨
                   (∃ u : (sc₀ n).grid, y u = true ∧ u.val ∈ candidates (sc₀ n) r st ∧
                      u ≠ z ∧ det w z.val u.val = 0))
               then 1 else 0)
          else 0
      else 0 := by
  intro plan s0 s1
  by_cases hzC : z.val ∈ candidates (sc₀ n) r st
  · rw [ite_eq_left hzC]
    have hcomp_eq : ∀ w, compensator (sc₀ n) (r + 1) s1 w = compensator (sc₀ n) (r + 1) s0 w := by
      intro w; unfold compensator; rw [transition_longSurvival_eq]
    have hs1_raw : s1.raw = insert z.val s0.raw :=
      transition_raw_update_of_mem (sc₀ n) r st y z hzC
    have hst_sub_s0 : st.raw ⊆ s0.raw := by
      intro u hu; exact Finset.mem_union_left _ hu
    have hs0_sub_s1 : s0.raw ⊆ s1.raw := by
      rw [hs1_raw]; exact Finset.subset_insert _ _
    have hpsi_le1 : Bench.Tier1ODE.psi (clock (load plan v d (r + 1))) ≤ 1 :=
      psi_le_one (clock_nonneg _)
    have hpsi_nn : 0 ≤ Bench.Tier1ODE.psi (clock (load plan v d (r + 1))) :=
      (psi_pos (clock_nonneg _)).le
    have hside_nn : (0 : ℝ) ≤ plan.side := Nat.cast_nonneg _
    have hcomp_nn : ∀ w, 0 ≤ compensator (sc₀ n) (r + 1) s0 w := fun w => by
      rw [show sc₀ n = schedule (certifiedPlan cutoff0 eta0 n) from (NibbleMedLineGamma.schedule_certifiedPlan_eq n).symm]; unfold compensator; rw [schedule_shortSurvival_eq]
      exact mul_nonneg (shortWeight_pos plan (r + 1) w).le
        (transition_longSurvival_nonneg (sc₀ n) r st (fun u => (hlong_p u).le) _ w)
    have hsc : schedule plan = sc₀ n := NibbleMedLineGamma.schedule_certifiedPlan_eq n
    unfold shortLineObservable
    rw [hsc, ← mul_sub, abs_mul, abs_of_nonneg (div_nonneg hpsi_nn hside_nn),
      ← Finset.sum_sub_distrib]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
      (div_nonneg hpsi_nn hside_nn)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun w hw => ?_
    have hvw : detFromLine v d w = 0 := (Finset.mem_filter.mp hw).2
    by_cases ho_st : IsOpenExceptLine v d (st.raw : Set Point) w
    · rw [ite_eq_left ho_st]
      by_cases ho0 : IsOpenExceptLine v d (s0.raw : Set Point) w
      · have hterm_bound :
            |((if IsOpenExceptLine v d (s1.raw : Set Point) w then
                vertexHarmonicExcept plan s1.raw (r + 1) m w d / compensator (sc₀ n) (r + 1) s1 w
              else 0) -
              (if IsOpenExceptLine v d (s0.raw : Set Point) w then
                vertexHarmonicExcept plan s0.raw (r + 1) m w d / compensator (sc₀ n) (r + 1) s0 w
              else 0))| ≤
              certifiedVertexCap / compensator (sc₀ n) (r + 1) s0 w := by
          rw [hcomp_eq w]
          have hlt0 : ∀ d' ∈ (shortDirections cutoff0).erase d, (lineSupport s0.raw w d').card < 2 :=
            fun d' hd' => lineSupport_card_lt_two_of_isOpenExceptLine plan s0.raw
              (by rwa [certifiedPlan_cutoff]) ho0 hvw (by rwa [certifiedPlan_cutoff])
          have hb0 := certified_vertexHarmonicExcept_bounds hcut hrm s0 w d hlt0
          have h0_nn : 0 ≤ vertexHarmonicExcept plan s0.raw (r + 1) m w d :=
            (show 0 ≤ certifiedHarmonicLower by
              unfold certifiedHarmonicLower
              exact inv_nonneg.mpr (pow_nonneg (add_nonneg zero_le_one UShort_nonneg) _)).trans hb0.1
          by_cases ho1 : IsOpenExceptLine v d (s1.raw : Set Point) w
          · have hlt1 : ∀ d' ∈ (shortDirections cutoff0).erase d, (lineSupport s1.raw w d').card < 2 :=
              fun d' hd' => lineSupport_card_lt_two_of_isOpenExceptLine plan s1.raw
                (by rwa [certifiedPlan_cutoff]) ho1 hvw (by rwa [certifiedPlan_cutoff])
            have hb1 := certified_vertexHarmonicExcept_bounds hcut hrm s1 w d hlt1
            have h1_nn : 0 ≤ vertexHarmonicExcept plan s1.raw (r + 1) m w d :=
              (show 0 ≤ certifiedHarmonicLower by
                unfold certifiedHarmonicLower
                exact inv_nonneg.mpr (pow_nonneg (add_nonneg zero_le_one UShort_nonneg) _)).trans hb1.1
            rw [ite_eq_left ho1, ite_eq_left ho0, ← sub_div, abs_div,
              abs_of_nonneg (hcomp_nn w)]
            refine div_le_div_of_nonneg_right ?_ (hcomp_nn w)
            rw [abs_le]
            exact ⟨by linarith [hb0.2, h1_nn], by linarith [hb1.2, h0_nn]⟩
          · rw [ite_eq_right ho1, ite_eq_left ho0, zero_sub, abs_neg,
              abs_of_nonneg (div_nonneg h0_nn (hcomp_nn w))]
            exact div_le_div_of_nonneg_right hb0.2 (hcomp_nn w)
        by_cases hwz : w = z.val
        · rw [ite_eq_left hwz, mul_one]
          calc
            Bench.Tier1ODE.psi (clock (load plan v d (r + 1))) / (plan.side : ℝ) *
                |_ - _|
              ≤ (1 / (plan.side : ℝ)) * (certifiedVertexCap / compensator (sc₀ n) (r + 1) s0 w) :=
                mul_le_mul (div_le_div_of_nonneg_right hpsi_le1 hside_nn) hterm_bound
                  (abs_nonneg _) (div_nonneg zero_le_one hside_nn)
            _ = _ := by
                generalize certifiedVertexCap = C
                generalize (plan.side : ℝ) = s
                ring
        · rw [ite_eq_right hwz]
          by_cases hcond : detFromLine v d z.val ≠ 0 ∧
              ((∃ d' ∈ (shortDirections cutoff0).erase d, detFromLine w d' z.val = 0) ∨
               (∃ u ∈ st.raw, u ≠ z.val ∧ det w z.val u = 0) ∨
               (∃ u : (sc₀ n).grid, y u = true ∧ u.val ∈ candidates (sc₀ n) r st ∧
                  u ≠ z ∧ det w z.val u.val = 0))
          · rw [ite_eq_left hcond, mul_one]
            calc
              Bench.Tier1ODE.psi (clock (load plan v d (r + 1))) / (plan.side : ℝ) *
                  |_ - _|
                ≤ (1 / (plan.side : ℝ)) * (certifiedVertexCap / compensator (sc₀ n) (r + 1) s0 w) :=
                  mul_le_mul (div_le_div_of_nonneg_right hpsi_le1 hside_nn) hterm_bound
                    (abs_nonneg _) (div_nonneg zero_le_one hside_nn)
              _ = _ := by
                  generalize certifiedVertexCap = C
                  generalize (plan.side : ℝ) = s
                  ring
          · rw [ite_eq_right hcond, mul_zero]
            have ho1 : IsOpenExceptLine v d (s1.raw : Set Point) w := by
              refine ⟨?_, ?_⟩
              · rw [Finset.mem_coe, hs1_raw, Finset.mem_insert]
                rintro (h | h)
                · exact hwz h
                · exact ho0.1 h
              · intro a ha b hb hab hoff hdet
                rw [Finset.mem_coe, hs1_raw, Finset.mem_insert] at ha hb
                have hno_hit : detFromLine v d z.val = 0 ∨
                    (∀ u ∈ s0.raw, u ≠ z.val → det w z.val u ≠ 0) := by
                  by_cases hz_on : detFromLine v d z.val = 0
                  · exact Or.inl hz_on
                  · right
                    intro u hu huz hdet_u
                    apply hcond
                    refine ⟨hz_on, Or.inr ?_⟩
                    simp only [s0, transition, advance, Finset.mem_union, drawn,
                      Finset.mem_filter] at hu
                    rcases hu with hu_st | ⟨huC, huB⟩
                    · exact Or.inl ⟨u, hu_st, huz, hdet_u⟩
                    · right
                      have huG : u ∈ (sc₀ n).grid := ((mem_candidates_iff _ _ _ _).mp huC).1
                      rw [liftBits, dif_pos huG] at huB
                      have hne : (⟨u, huG⟩ : (sc₀ n).grid) ≠ z :=
                        fun h => huz (congrArg Subtype.val h)
                      rw [Function.update_of_ne hne] at huB
                      exact ⟨⟨u, huG⟩, huB, huC, hne, hdet_u⟩
                rcases ha with rfl | ha0 <;> rcases hb with rfl | hb0
                · exact absurd rfl hab
                · rcases hno_hit with hz_on | hno
                  · have hd_ne : d ≠ (0, 0) := (shortDirection_data hd).2.2.2
                    have hwz_d : detFromLine w d z.val = 0 := by
                      unfold detFromLine at hvw hz_on ⊢; linarith
                    have hb_w := (det_eq_zero_iff_detFromLine_eq_zero hd_ne (Ne.symm hwz) hwz_d b).mp hdet
                    have hb_v : detFromLine v d b = 0 := by
                      unfold detFromLine at hvw hb_w ⊢; linarith
                    rcases hoff with h | h
                    · exact h hz_on
                    · exact h hb_v
                  · exact absurd hdet (hno b hb0 hab.symm)
                · rcases hno_hit with hz_on | hno
                  · have hd_ne : d ≠ (0, 0) := (shortDirection_data hd).2.2.2
                    have hwz_d : detFromLine w d z.val = 0 := by
                      unfold detFromLine at hvw hz_on ⊢; linarith
                    have hdet' : det w z.val a = 0 := by unfold det at hdet ⊢; linarith
                    have ha_w := (det_eq_zero_iff_detFromLine_eq_zero hd_ne (Ne.symm hwz) hwz_d a).mp hdet'
                    have ha_v : detFromLine v d a = 0 := by
                      unfold detFromLine at hvw ha_w ⊢; linarith
                    rcases hoff with h | h
                    · exact h ha_v
                    · exact h hz_on
                  · exact absurd (show det w z.val a = 0 by unfold det at hdet ⊢; linarith) (hno a ha0 hab)
                · exact ho0.2 a ha0 b hb0 hab hoff hdet
            have hvh_eq : vertexHarmonicExcept plan s1.raw (r + 1) m w d =
                vertexHarmonicExcept plan s0.raw (r + 1) m w d := by
              unfold vertexHarmonicExcept
              rw [certifiedPlan_cutoff n]
              refine Finset.prod_congr rfl fun d' hd' => ?_
              have hls_eq : lineSupport s1.raw w d' = lineSupport s0.raw w d' := by
                ext u
                simp only [lineSupport, lineVertices, Finset.mem_filter, Finset.mem_erase, hs1_raw,
                  Finset.mem_insert]
                constructor
                · rintro ⟨⟨huw, hu1⟩, hud'⟩
                  rcases hu1 with hu_eq | hu0
                  · rw [hu_eq] at huw hud'
                    exfalso
                    by_cases hz_on : detFromLine v d z.val = 0
                    · have hwz_d : detFromLine w d z.val = 0 := by
                        unfold detFromLine at hvw hz_on ⊢; linarith
                      have heq_d := eq_of_mem_shortDirections_detFromLine hd
                        (Finset.mem_of_mem_erase hd') huw hwz_d hud'
                      exact (Finset.mem_erase.mp hd').1 heq_d.symm
                    · exact hcond ⟨hz_on, Or.inl ⟨d', hd', hud'⟩⟩
                  · exact ⟨⟨huw, hu0⟩, hud'⟩
                · rintro ⟨⟨huw, hu0⟩, hud'⟩
                  exact ⟨⟨huw, Or.inr hu0⟩, hud'⟩
              rw [hls_eq]
            rw [ite_eq_left ho1, ite_eq_left ho0, hvh_eq, hcomp_eq w, sub_self, abs_zero, mul_zero]
      · have ho1 : ¬ IsOpenExceptLine v d (s1.raw : Set Point) w := fun h1 => by
          apply ho0
          refine ⟨fun h => h1.1 (hs0_sub_s1 h), fun a ha b hb hab hdet =>
            h1.2 a (hs0_sub_s1 ha) b (hs0_sub_s1 hb) hab hdet⟩
        rw [ite_eq_right ho1, ite_eq_right ho0, sub_self, abs_zero, mul_zero]
        have hcap_nn : 0 ≤ certifiedVertexCap := by
          unfold certifiedVertexCap
          exact mul_nonneg zero_le_two (pow_nonneg (zero_le_one.trans one_le_shortFactorCap) _)
        exact mul_nonneg (div_nonneg hcap_nn (mul_nonneg hside_nn (hcomp_nn w)))
          (by split_ifs <;> norm_num)
    · rw [ite_eq_right ho_st]
      have ho0 : ¬ IsOpenExceptLine v d (s0.raw : Set Point) w := fun h0 => by
        apply ho_st
        refine ⟨fun h => h0.1 (hst_sub_s0 h), fun a ha b hb hab hdet =>
          h0.2 a (hst_sub_s0 ha) b (hst_sub_s0 hb) hab hdet⟩
      have ho1 : ¬ IsOpenExceptLine v d (s1.raw : Set Point) w := fun h1 => by
        apply ho_st
        refine ⟨fun h => h1.1 (hs0_sub_s1 (hst_sub_s0 h)), fun a ha b hb hab hdet =>
          h1.2 a (hs0_sub_s1 (hst_sub_s0 ha)) b (hs0_sub_s1 (hst_sub_s0 hb)) hab hdet⟩
      rw [ite_eq_right ho1, ite_eq_right ho0, sub_self, abs_zero, mul_zero]
  · rw [ite_eq_right hzC]
    have htr : s1 = s0 := transition_raw_update_of_not_mem (sc₀ n) r st y z hzC
    rw [htr, sub_self, abs_zero]

noncomputable def wMaxConst : ℝ :=
  max (2 * g3ShortK + 2 * Real.exp UShort) (2 * g3K + 1) + 1

theorem wMaxConst_pos : 0 < wMaxConst := by
  unfold wMaxConst
  have h1 : 0 ≤ 2 * g3K + 1 := by linarith [g3K_nonneg]
  linarith [le_max_right (2 * g3ShortK + 2 * Real.exp UShort) (2 * g3K + 1)]

noncomputable def event2Thresh (n r : ℕ) : ℝ :=
  30 * wMaxConst * (certifiedPlan cutoff0 eta0 n).increment r * (1 + Real.log (n : ℝ))

theorem event2Weight_le_wMax :
    ∀ᶠ n : ℕ in atTop, ∀ r < R₀ n, ∀ st,
      Reachable (sc₀ n) r 0 initial st →
      ((r = 0 ∧ st = initial) ∨ P n r st) →
      ∀ w ∈ RawNibbleTarget.grid n,
        OpenFlipWitness.IsOpen (st.raw : Set Point) w →
        ∀ w' : (sc₀ n).grid,
          event2Weight (sc₀ n) r st w w' ≤
            wMaxConst * (certifiedPlan cutoff0 eta0 n).increment r := by
  filter_upwards [eventually_ge_atTop (3 : ℕ), eventually_cutoff0_le_aStar0,
    certifiedSchedule_setup cutoff0 eta0] with n hn3 hcut hsetup
  obtain ⟨_, _, _, hshort⟩ := hsetup
  have hn1 : 1 ≤ n := by omega
  have haStar_n : aStar0 n ≤ n := NibbleConcreteG1G2G3G4Defs.aStar0_le_side hn1
  have hcut_n : cutoff0 ≤ n := hcut.trans haStar_n
  have hgrid := sc₀_grid_eq n
  have hplan_grid := certifiedPlan_grid_eq n
  have hplan_side := certifiedPlan_side_eq n
  intro r hr st hreach hst w hwG hw_open w'
  have hinc_nn : 0 ≤ (certifiedPlan cutoff0 eta0 n).increment r := certified_increment_nonneg n r
  have hlong := reachable_longSurvival_nonneg (sc₀ n) r 0 initial st hreach (fun _ => zero_le_one)
  unfold event2Weight
  by_cases hcond : w'.val ∈ candidates (sc₀ n) r st ∧ w'.val ≠ w
  · rw [ite_eq_left hcond]
    obtain ⟨hw'C, hw'ne⟩ := hcond
    have hw'G : w'.val ∈ RawNibbleTarget.grid n := hgrid ▸ ((mem_candidates_iff _ _ _ _).mp hw'C).1
    obtain ⟨d, hd_mem, hd_size_nd, hd_det⟩ := canonical_dir_of_pair w w'.val hw'ne
    obtain ⟨_, hd_prim, hd_or⟩ := mem_shortDirections_iff.mp hd_mem
    have hss : directionSize d = stepSize w w'.val := by
      rw [hd_size_nd, directionSize_normalizedDirection_eq_stepSize]
    have hd_pos : 0 < directionSize d := by
      unfold directionSize
      have hne : d ≠ (0, 0) := by
        intro h0; rw [h0] at hd_prim; simp at hd_prim
      have : d.1 ≠ 0 ∨ d.2 ≠ 0 := by by_contra! h; exact hne (Prod.ext h.1 h.2)
      rcases this with h | h <;> omega
    have hd_ne : d ≠ (0, 0) := by
      intro h0; rw [h0] at hd_pos; simp [directionSize] at hd_pos
    have hd_le_n : directionSize d ≤ n := by
      rw [hss]
      unfold stepSize directionSize
      have hwB := (RawNibbleTarget.mem_grid_iff n w).mp hwG
      have hw'B := (RawNibbleTarget.mem_grid_iff n w'.val).mp hw'G
      obtain ⟨h1, h2, h3, h4⟩ := hwB; obtain ⟨h1', h2', h3', h4'⟩ := hw'B; exact (Nat.div_le_self _ _).trans (max_le (by omega) (by omega))
    have hsub : (candidates (sc₀ n) r st).filter (fun u => u ≠ w ∧ u ≠ w'.val ∧ det w w'.val u = 0) ⊆
        eligible (sc₀ n) r st (lineVertices (sc₀ n).grid w d) := by
      intro u hu
      obtain ⟨huC, _, _, hdet⟩ := Finset.mem_filter.mp hu
      have huG : u ∈ (sc₀ n).grid := ((mem_candidates_iff _ _ _ _).mp huC).1
      have hud : detFromLine w d u = 0 :=
        (det_eq_zero_iff_detFromLine_eq_zero hd_ne hw'ne hd_det u).mp hdet
      exact Finset.mem_inter.mpr ⟨huC, Finset.mem_filter.mpr ⟨huG, hud⟩⟩
    have hsum_le : (∑ u ∈ (candidates (sc₀ n) r st).filter
          (fun u => u ≠ w ∧ u ≠ w'.val ∧ det w w'.val u = 0), sampling (sc₀ n) r st u) ≤
        (certifiedPlan cutoff0 eta0 n).increment r *
          hittingWeight (sc₀ n) r st (lineVertices (sc₀ n).grid w d) := by
      have h1 : ∀ u ∈ (candidates (sc₀ n) r st).filter
            (fun u => u ≠ w ∧ u ≠ w'.val ∧ det w w'.val u = 0),
          sampling (sc₀ n) r st u ≤
            (certifiedPlan cutoff0 eta0 n).increment r *
              (1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st u)) := by
        intro u _
        rw [NibbleMedLineGamma.certifiedPlan_increment_eq n r]
        unfold sampling
        split_ifs
        · exact (min_le_right _ _).trans_eq (div_eq_mul_one_div _ _)
        · exact mul_nonneg (by rw [← NibbleMedLineGamma.certifiedPlan_increment_eq]; exact hinc_nn)
            (div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hshort r u) (hlong u))))
      refine (Finset.sum_le_sum h1).trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ hinc_nn
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ =>
        div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hshort r u) (hlong u)))
    have hhit_le : hittingWeight (sc₀ n) r st (lineVertices (sc₀ n).grid w d) ≤ wMaxConst := by
      rcases hst with ⟨rfl, rfl⟩ | hP
      · unfold hittingWeight eligible
        have hcomp : ∀ u ∈ candidates (sc₀ n) 0 initial ∩ lineVertices (sc₀ n).grid w d,
            1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) 0 initial u) = 1 / (n : ℝ) := by
          intro u _
          have hc : compensator (sc₀ n) 0 initial u = 1 := by
            rw [show sc₀ n = schedule (certifiedPlan cutoff0 eta0 n) from (NibbleMedLineGamma.schedule_certifiedPlan_eq n).symm]; simp [compensator, initial, schedule, shortWeight_initial]
          rw [hc, mul_one, sc₀_side_eq]
        rw [Finset.sum_congr rfl hcomp, Finset.sum_const, nsmul_eq_mul, mul_one_div]
        have hsub0 : candidates (sc₀ n) 0 initial ∩ lineVertices (sc₀ n).grid w d ⊆
            lineVertices (RawNibbleTarget.grid n ∩ (sc₀ n).rectangle 0) w d := by
          intro u hu
          obtain ⟨huC, huL⟩ := Finset.mem_inter.mp hu
          have hC := (mem_candidates_iff _ _ _ _).mp huC
          exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hgrid ▸ hC.1, hC.2.1⟩, (Finset.mem_filter.mp huL).2⟩
        have h2 := (div_le_div_of_nonneg_right
          (show ((candidates (sc₀ n) 0 initial ∩ lineVertices (sc₀ n).grid w d).card : ℝ) ≤
              (lineVertices (RawNibbleTarget.grid n ∩ (sc₀ n).rectangle 0) w d).card by
            exact_mod_cast Finset.card_le_card hsub0)
          (Nat.cast_nonneg n)).trans
          (lineVertices_rect_card_div_le_dir hn1 ((sc₀ n).rectangle 0) w d hd_prim hd_pos hd_le_n)
        have ha1 : (1 : ℝ) ≤ directionSize d := by exact_mod_cast hd_pos
        have hle2 : 2 / (directionSize d : ℝ) ≤ 2 := div_le_self (by norm_num) ha1
        have h2_le_w : 2 ≤ wMaxConst := by
          unfold wMaxConst
          have : 2 ≤ 2 * g3K + 1 := by
            unfold g3K; linarith [eta0_pos]
          linarith [le_max_right (2 * g3ShortK + 2 * Real.exp UShort) (2 * g3K + 1)]
        exact h2.trans (hle2.trans h2_le_w)
      · have hcard_le1 : (lineVertices (certifiedPlan cutoff0 eta0 n).grid w d ∩ st.raw).card ≤ 1 := by
          by_contra! hbad
          obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by decide : 1 < 2) hbad)
          obtain ⟨haL, haR⟩ := Finset.mem_inter.mp ha
          obtain ⟨hbL, hbR⟩ := Finset.mem_inter.mp hb
          have hwa : a ≠ w := fun h => hw_open.1 (h ▸ haR)
          have hdet : det w a b = 0 :=
            (det_eq_zero_iff_detFromLine_eq_zero hd_ne hwa (Finset.mem_filter.mp haL).2 b).mpr
              (Finset.mem_filter.mp hbL).2
          exact hw_open.2 a haR b hbR hab hdet
        by_cases hds : directionSize d ≤ cutoff0
        · have hd_cut : d ∈ shortDirections cutoff0 := mem_shortDirections_iff.mpr ⟨hds, hd_prim, hd_or⟩
          have hcap : hittingWeight (sc₀ n) r st (lineVertices (certifiedPlan cutoff0 eta0 n).grid w d) ≤
              g3ShortK * (((lineVertices ((certifiedPlan cutoff0 eta0 n).grid ∩
                (certifiedPlan cutoff0 eta0 n).rectangle r) w d).card : ℝ) /
                (certifiedPlan cutoff0 eta0 n).side) + g3ShortFloor n := by
            have h := hittingWeight_le_of_G3short hcut_n (P_g3short hP) hwG hd_cut hcard_le1
            rw [mul_div_assoc] at h
            exact h
          have hdiv : ((lineVertices ((certifiedPlan cutoff0 eta0 n).grid ∩
              (certifiedPlan cutoff0 eta0 n).rectangle r) w d).card : ℝ) /
              (certifiedPlan cutoff0 eta0 n).side ≤ 2 := by
            rw [hplan_grid, hplan_side]
            exact lineVertices_rect_card_div_le_two hn1 hcut_n
              ((certifiedPlan cutoff0 eta0 n).rectangle r) w d hd_cut
          have hfl_le : g3ShortFloor n ≤ 2 * Real.exp UShort := by
            unfold g3ShortFloor g3Floor
            have hle1 : (n : ℝ) ^ (-(eta0 / 4)) ≤ 1 :=
              Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1) (by norm_num [eta0])
            nlinarith [Real.exp_pos UShort]
          rw [hgrid, ← hplan_grid]
          unfold wMaxConst
          have := le_max_left (2 * g3ShortK + 2 * Real.exp UShort) (2 * g3K + 1)
          linarith [hcap, mul_le_mul_of_nonneg_left hdiv g3ShortK_nonneg, hfl_le]
        · by_cases hdm : directionSize d ≤ aStar0 n
          · have hd_med : d ∈ (shortDirections (aStar0 n)).filter (fun x => cutoff0 < directionSize x) :=
              Finset.mem_filter.mpr ⟨mem_shortDirections_iff.mpr ⟨hdm, hd_prim, hd_or⟩, by omega⟩
            have hcap : hittingWeight (sc₀ n) r st (lineVertices (certifiedPlan cutoff0 eta0 n).grid w d) ≤
                g3K * (((lineVertices ((certifiedPlan cutoff0 eta0 n).grid ∩
                  (certifiedPlan cutoff0 eta0 n).rectangle r) w d).card : ℝ) /
                  (certifiedPlan cutoff0 eta0 n).side) + g3Floor n := by
              have h := P_g3 hP w hwG d hd_med hcard_le1
              rw [mul_div_assoc] at h
              exact h
            have hdiv := lineVertices_rect_card_div_le_dir hn1
              ((certifiedPlan cutoff0 eta0 n).rectangle r) w d hd_prim hd_pos (hdm.trans haStar_n)
            have ha1 : (1 : ℝ) ≤ directionSize d := by exact_mod_cast hd_pos
            have hdiv2 : ((lineVertices ((certifiedPlan cutoff0 eta0 n).grid ∩
                (certifiedPlan cutoff0 eta0 n).rectangle r) w d).card : ℝ) /
                (certifiedPlan cutoff0 eta0 n).side ≤ 2 := by
              rw [hplan_grid, hplan_side]
              exact hdiv.trans (div_le_self (by norm_num) ha1)
            have hfl1 : g3Floor n ≤ 1 := by
              unfold g3Floor
              exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1) (by norm_num [eta0])
            rw [hgrid, ← hplan_grid]
            unfold wMaxConst
            have := le_max_right (2 * g3ShortK + 2 * Real.exp UShort) (2 * g3K + 1)
            linarith [hcap, mul_le_mul_of_nonneg_left hdiv2 g3K_nonneg, hfl1]
          · have hss_gt : aStar0 n < stepSize w w'.val := by
              rw [← hss]; omega
            have hmem_chk : (w, w'.val) ∈ NibbleConcreteG2Closure.g2Checks n := by
              unfold NibbleConcreteG2Closure.g2Checks
              exact Finset.mem_product.mpr ⟨hwG, hw'G⟩
            have hcap := P_g2line hP (w, w'.val) hmem_chk hss_gt
            have hline_eq : lineVertices (sc₀ n).grid w d = NibbleConcreteG2Closure.g2Line n (w, w'.val) := by
              ext u
              simp only [lineVertices, NibbleConcreteG2Closure.g2Line, lineTrace,
                Finset.mem_filter, hgrid]
              exact and_congr_right fun _ =>
                (det_eq_zero_iff_detFromLine_eq_zero hd_ne hw'ne hd_det u).symm
            rw [hline_eq]
            have hle1 : (n : ℝ) ^ (-(eta0 / 8)) ≤ 1 :=
              Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1) (by norm_num [eta0])
            have h1_le_w : 1 ≤ wMaxConst := by
              unfold wMaxConst
              have : 0 ≤ 2 * g3K + 1 := by linarith [g3K_nonneg]
              linarith [le_max_right (2 * g3ShortK + 2 * Real.exp UShort) (2 * g3K + 1)]
            exact hcap.trans (hle1.trans h1_le_w)
    exact hsum_le.trans (by
      have := mul_le_mul_of_nonneg_left hhit_le hinc_nn
      linarith)
  · rw [ite_eq_right hcond]
    exact mul_nonneg wMaxConst_pos.le hinc_nn

def g3shortEx1 (n t : ℕ) (out : State) : Prop :=
  GoodPrefix (sc₀ n) (P n) t out ∧ ¬ Cq n (t + 1) out

def g3shortEx2 (n t : ℕ) (v d : Point) (out : State) : Prop :=
  ∃ r ≤ t,
    let sr := run (sc₀ n) (decode out) r
    GoodPrefix (sc₀ n) (P n) r sr ∧
    ((r = 0 ∧ sr = initial) ∨ P n r sr) ∧
    (lineVertices (certifiedPlan cutoff0 eta0 n).grid v d ∩ sr.raw).card ≤ 1 ∧
    ∃ w ∈ lineVertices ((certifiedPlan cutoff0 eta0 n).grid ∩
        (certifiedPlan cutoff0 eta0 n).rectangle (t + 1)) v d,
      IsOpenExceptLine v d (sr.raw : Set Point) w ∧
      event2Thresh n r <
        WeightedBernoulliChernoff.score (event2Weight (sc₀ n) r sr w)
          (fun u => decode out r u.val)

def g3shortException (n t : ℕ) (v d : Point) (out : State) : Prop :=
  g3shortEx1 n t out ∨ g3shortEx2 n t v d out

theorem g3shortEx2_prob_le :
    ∀ᶠ n : ℕ in atTop, ∀ t < R₀ n, ∀ v ∈ RawNibbleTarget.grid n,
      ∀ d ∈ shortDirections cutoff0,
        expectationFrom (sc₀ n) (fun out => if g3shortEx2 n t v d out then (1 : ℝ) else 0)
            (t + 1) 0 initial ≤
          (R₀ n : ℝ) * (n : ℝ) * (n : ℝ) ^ (-30 : ℝ) := by
  have hlim : Tendsto (fun n : ℕ =>
      (Real.exp 1 * activeCodegConst / (30 * wMaxConst)) * (n : ℝ) ^ (-eta0 / 5))
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(eta0 / 5))) atTop (𝓝 0) :=
      tendsto_natCast_rpow_neg_atTop (by norm_num [eta0])
    have h1 := h0.const_mul (Real.exp 1 * activeCodegConst / (30 * wMaxConst))
    rw [mul_zero] at h1
    refine h1.congr fun n => ?_
    rw [show -eta0 / 5 = -(eta0 / 5) by ring]
  filter_upwards [eventually_ge_atTop (3 : ℕ), certifiedSchedule_setup cutoff0 eta0,
    offDiagPairMass_le_of_active, event2Weight_le_wMax,
    hlim.eventually_le_const (Real.exp_pos (-1))] with
    n hn3 hsetup hoff hwmax hsmall
  obtain ⟨_, _, hinc, hshort⟩ := hsetup
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hnR
  have h1log : 1 ≤ 1 + Real.log (n : ℝ) := by linarith
  have hplan_grid := certifiedPlan_grid_eq n
  have hgrid := sc₀_grid_eq n
  intro t ht v hvG d hd
  let plan := certifiedPlan cutoff0 eta0 n
  let L := lineVertices (plan.grid ∩ plan.rectangle (t + 1)) v d
  let good2 : ℕ → State → Prop := fun q s =>
    ∀ r < q, r < t + 1 →
      let sr := run (sc₀ n) (decode s) r
      GoodPrefix (sc₀ n) (P n) r sr →
      ((r = 0 ∧ sr = initial) ∨ P n r sr) →
      (lineVertices plan.grid v d ∩ sr.raw).card ≤ 1 →
      ∀ w ∈ L, IsOpenExceptLine v d (sr.raw : Set Point) w →
        WeightedBernoulliChernoff.score (event2Weight (sc₀ n) r sr w)
          (fun u => decode s r u.val) ≤ event2Thresh n r
  have hgood0 : good2 0 initial := fun r hr => absurd hr (Nat.not_lt_zero r)
  have hstep : ∀ r st, Reachable (sc₀ n) r 0 initial st → good2 r st →
      (∑ bits : (sc₀ n).grid → Bool, roundLaw (sc₀ n) r st bits *
        (if good2 (r + 1) (transition (sc₀ n) r st bits) then (0 : ℝ) else 1)) ≤
        if r < t + 1 then (n : ℝ) * (n : ℝ) ^ (-30 : ℝ) else 0 := by
    intro r st hreach hgr
    by_cases hrt : r < t + 1
    · rw [ite_eq_left hrt]
      have hrR : r < R₀ n := by omega
      have hst_sub : st.raw ⊆ (sc₀ n).grid :=
        reachable_raw_subset_grid (sc₀ n) r 0 initial st (by simp [initial]) hreach
      have hlong := reachable_longSurvival_nonneg (sc₀ n) r 0 initial st hreach (fun _ => zero_le_one)
      by_cases hpre : GoodPrefix (sc₀ n) (P n) r st ∧ ((r = 0 ∧ st = initial) ∨ P n r st) ∧
          (lineVertices plan.grid v d ∩ st.raw).card ≤ 1
      · obtain ⟨hgp, hP0, hcard⟩ := hpre
        have hbad_sub : ∀ bits : (sc₀ n).grid → Bool,
            (if good2 (r + 1) (transition (sc₀ n) r st bits) then (0 : ℝ) else 1) ≤
              ∑ w ∈ L,
                if IsOpenExceptLine v d (st.raw : Set Point) w ∧
                    event2Thresh n r < WeightedBernoulliChernoff.score (event2Weight (sc₀ n) r st w) bits
                then (1 : ℝ) else 0 := by
          intro bits
          by_cases hg1 : good2 (r + 1) (transition (sc₀ n) r st bits)
          · rw [ite_eq_left hg1]
            exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
          · rw [ite_eq_right hg1]
            have hex : ∃ w ∈ L, IsOpenExceptLine v d (st.raw : Set Point) w ∧
                event2Thresh n r <
                  WeightedBernoulliChernoff.score (event2Weight (sc₀ n) r st w) bits := by
              by_contra! hall
              apply hg1
              intro r' hr' hr't
              dsimp only
              intro hgp' hP0' hcard' w hwL ho'
              by_cases hr_lt : r' < r
              · have hdec_eq := decode_transition_eq_of_lt (sc₀ n) r st bits hr_lt
                have hrun_eq := run_decode_transition_eq_of_le (sc₀ n) r st bits (Nat.le_of_lt hr_lt)
                simpa only [hdec_eq, hrun_eq] using
                  hgr r' hr_lt hr't (by rwa [hrun_eq] at hgp') (by rwa [hrun_eq] at hP0')
                    (by rwa [hrun_eq] at hcard') w hwL (by rwa [hrun_eq] at ho')
              · have hr_eq : r' = r := by omega
                subst r'
                have hrun_r : run (sc₀ n) (decode (transition (sc₀ n) r st bits)) r = st := by
                  rw [run_decode_transition_eq_of_le (sc₀ n) r st bits le_rfl,
                    reachable_replay (sc₀ n) r st hreach]
                rw [hrun_r] at ho' ⊢
                have hsc_eq : WeightedBernoulliChernoff.score (event2Weight (sc₀ n) r st w)
                      (fun u => decode (transition (sc₀ n) r st bits) r u.val) =
                    WeightedBernoulliChernoff.score (event2Weight (sc₀ n) r st w) bits := by
                  unfold WeightedBernoulliChernoff.score
                  refine Finset.sum_congr rfl fun u _ => ?_
                  by_cases huC : u.val ∈ candidates (sc₀ n) r st
                  · have hbit : decode (transition (sc₀ n) r st bits) r u.val = bits u := by
                      unfold decode transition advance
                      dsimp only
                      have hnot : u.val ∉ st.raw := ((mem_candidates_iff _ _ _ _).mp huC).2.2.1
                      by_cases hbu : bits u = true
                      · have hd_mem : u.val ∈ drawn (sc₀ n) r st (liftBits (sc₀ n).grid bits) :=
                          Finset.mem_filter.mpr ⟨huC, by rw [liftBits_at]; exact hbu⟩
                        simp [hd_mem, hnot, hbu]
                      · have hd_not : u.val ∉ drawn (sc₀ n) r st (liftBits (sc₀ n).grid bits) := by
                          simp [drawn, liftBits_at, hbu]
                        have hbf : bits u = false := Bool.eq_false_iff.mpr hbu
                        simp [hd_not, hnot, hbf]
                    dsimp only; rw [hbit]
                  · have hw0 : event2Weight (sc₀ n) r st w u = 0 := by
                      unfold event2Weight; simp [huC]
                    simp [hw0]
                rw [hsc_eq]
                exact hall w hwL ho'
            obtain ⟨w0, hw0L, ho0, hge0⟩ := hex
            calc
              (1 : ℝ) = if IsOpenExceptLine v d (st.raw : Set Point) w0 ∧
                  event2Thresh n r < WeightedBernoulliChernoff.score (event2Weight (sc₀ n) r st w0) bits
                then (1 : ℝ) else 0 := by rw [ite_eq_left ⟨ho0, hge0⟩]
              _ ≤ ∑ w ∈ L, if IsOpenExceptLine v d (st.raw : Set Point) w ∧
                    event2Thresh n r < WeightedBernoulliChernoff.score (event2Weight (sc₀ n) r st w) bits
                  then (1 : ℝ) else 0 :=
                Finset.single_le_sum (f := fun w =>
                  if IsOpenExceptLine v d (st.raw : Set Point) w ∧
                    event2Thresh n r < WeightedBernoulliChernoff.score (event2Weight (sc₀ n) r st w) bits
                  then (1 : ℝ) else 0) (fun _ _ => by split_ifs <;> norm_num) hw0L
        have hswap : (∑ bits : (sc₀ n).grid → Bool, roundLaw (sc₀ n) r st bits *
              (if good2 (r + 1) (transition (sc₀ n) r st bits) then (0 : ℝ) else 1)) ≤
            ∑ w ∈ L, if IsOpenExceptLine v d (st.raw : Set Point) w then
              (∑ bits : (sc₀ n).grid → Bool, roundLaw (sc₀ n) r st bits *
                (if event2Thresh n r < WeightedBernoulliChernoff.score (event2Weight (sc₀ n) r st w) bits
                 then (1 : ℝ) else 0))
            else 0 := by
          calc
            _ ≤ ∑ bits : (sc₀ n).grid → Bool, roundLaw (sc₀ n) r st bits *
                  (∑ w ∈ L, if IsOpenExceptLine v d (st.raw : Set Point) w ∧
                      event2Thresh n r < WeightedBernoulliChernoff.score (event2Weight (sc₀ n) r st w) bits
                    then (1 : ℝ) else 0) :=
                Finset.sum_le_sum fun bits _ =>
                  mul_le_mul_of_nonneg_left (hbad_sub bits)
                    (roundLaw_nonneg (sc₀ n) r st bits (hinc r) (hshort r) hlong)
            _ = ∑ w ∈ L, ∑ bits : (sc₀ n).grid → Bool, roundLaw (sc₀ n) r st bits *
                  (if IsOpenExceptLine v d (st.raw : Set Point) w ∧
                      event2Thresh n r < WeightedBernoulliChernoff.score (event2Weight (sc₀ n) r st w) bits
                    then (1 : ℝ) else 0) := by
                simp_rw [Finset.mul_sum]; exact Finset.sum_comm
            _ = _ := by
                refine Finset.sum_congr rfl fun w _ => ?_
                by_cases ho : IsOpenExceptLine v d (st.raw : Set Point) w
                · simp [ho]
                · simp [ho]
        have hper_w : ∀ w ∈ L,
            (if IsOpenExceptLine v d (st.raw : Set Point) w then
              (∑ bits : (sc₀ n).grid → Bool, roundLaw (sc₀ n) r st bits *
                (if event2Thresh n r < WeightedBernoulliChernoff.score (event2Weight (sc₀ n) r st w) bits
                 then (1 : ℝ) else 0))
            else 0) ≤ (n : ℝ) ^ (-30 : ℝ) := by
          intro w hwL
          by_cases ho : IsOpenExceptLine v d (st.raw : Set Point) w
          · rw [ite_eq_left ho]
            have hw_grid : w ∈ lineVertices plan.grid v d := by
              simp only [L, lineVertices, Finset.mem_filter, Finset.mem_inter] at hwL ⊢
              exact ⟨hwL.1.1, hwL.2⟩
            have hwG : w ∈ RawNibbleTarget.grid n := hplan_grid ▸ (Finset.mem_filter.mp hw_grid).1
            have hwOpen : OpenFlipWitness.IsOpen (st.raw : Set Point) w :=
              (isOpen_iff_isOpenExceptLine (by rwa [hplan_grid, ← hgrid]) hcard hw_grid).mpr ho
            have hw_act : w ∈ activeVertices n r := by
              have hw_rect : w ∈ plan.rectangle (t + 1) :=
                (Finset.mem_inter.mp (Finset.mem_filter.mp hwL).1).2
              have hm_sub : plan.rectangle (t + 1) ⊆ activeVertices n (t + 1) := by
                rw [certifiedPlan_rectangle_eq]; exact rectangle_subset_activeVertices n (t + 1)
              exact activeVertices_anti (Nat.le_of_lt hrt) (hm_sub hw_rect)
            have hinc_nn : 0 ≤ plan.increment r := certified_increment_nonneg n r
            by_cases hinc_pos : 0 < plan.increment r
            · have hinc_sc_pos : 0 < (sc₀ n).increment r := by
                rwa [← NibbleMedLineGamma.certifiedPlan_increment_eq n r]
              have hpair := hoff r hrR st hreach hP0 w hw_act hwOpen
              have hwm := hwmax r hrR st hreach hP0 w hwG hwOpen
              have hM_pos : 0 < activeCodegConst * (1 + Real.log (n : ℝ)) := by
                have hac_pos : 0 < activeCodegConst := by
                  unfold activeCodegConst
                  exact add_pos_of_nonneg_of_pos
                    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
                      (mul_nonneg (by norm_num) (sq_nonneg _)))
                    (by norm_num)
                exact mul_pos hac_pos (by linarith)
              have hwMax_pos : 0 < wMaxConst * plan.increment r :=
                mul_pos wMaxConst_pos hinc_pos
              have hinc_le : plan.increment r ≤ (n : ℝ) ^ (-eta0 / 5) := by
                rw [NibbleMedLineGamma.certifiedPlan_increment_eq n r]
                exact certifiedSchedule_increment_le cutoff0 eta0 n r hn1
              have hratio_le : Real.exp 1 * ((sc₀ n).increment r ^ 2 *
                    (activeCodegConst * (1 + Real.log (n : ℝ)))) / event2Thresh n r ≤
                  Real.exp (-1) := by
                rw [← NibbleMedLineGamma.certifiedPlan_increment_eq n r]
                unfold event2Thresh
                have heq : Real.exp 1 * (plan.increment r ^ 2 *
                      (activeCodegConst * (1 + Real.log (n : ℝ)))) /
                    (30 * wMaxConst * plan.increment r * (1 + Real.log (n : ℝ))) =
                    (Real.exp 1 * activeCodegConst / (30 * wMaxConst)) * plan.increment r := by
                  have h1l : (1 + Real.log (n : ℝ)) ≠ 0 := by linarith
                  have hwm0 : wMaxConst ≠ 0 := wMaxConst_pos.ne'
                  field_simp [hinc_pos.ne', h1l, hwm0]
                rw [heq]
                exact (mul_le_mul_of_nonneg_left hinc_le
                  (div_nonneg (mul_nonneg (Real.exp_nonneg _) activeCodegConst_nonneg)
                    (mul_nonneg (by norm_num) wMaxConst_pos.le))).trans hsmall
              have hthresh_ge : (sc₀ n).increment r ^ 2 * (activeCodegConst * (1 + Real.log (n : ℝ))) ≤
                  event2Thresh n r := by
                have hpos_th : 0 < event2Thresh n r := by
                  unfold event2Thresh; exact mul_pos (mul_pos (mul_pos (by norm_num) wMaxConst_pos) hinc_pos) (by linarith)
                have h1 := (div_le_iff₀ hpos_th).mp hratio_le
                have hexp_ge1 : (1 : ℝ) ≤ Real.exp 1 := by
                  simpa using Real.add_one_le_exp (1 : ℝ)
                have hexp_le1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
                have hnn : 0 ≤ (sc₀ n).increment r ^ 2 * (activeCodegConst * (1 + Real.log (n : ℝ))) :=
                  mul_nonneg (sq_nonneg _) hM_pos.le
                nlinarith
              have hlt_le : (∑ bits : (sc₀ n).grid → Bool, roundLaw (sc₀ n) r st bits *
                    (if event2Thresh n r < WeightedBernoulliChernoff.score (event2Weight (sc₀ n) r st w) bits
                     then (1 : ℝ) else 0)) ≤
                  (∑ bits : (sc₀ n).grid → Bool, roundLaw (sc₀ n) r st bits *
                    (if event2Thresh n r ≤ WeightedBernoulliChernoff.score (event2Weight (sc₀ n) r st w) bits
                     then (1 : ℝ) else 0)) := by
                refine Finset.sum_le_sum fun bits _ =>
                  mul_le_mul_of_nonneg_left ?_ (roundLaw_nonneg (sc₀ n) r st bits (hinc r) (hshort r) hlong)
                split_ifs with h1 h2
                · exact le_rfl
                · exact absurd h1.le h2
                · exact zero_le_one
                · exact le_rfl
              have hch := event2_tail_of_pairMass (sc₀ n) r st w (wMaxConst * plan.increment r)
                (activeCodegConst * (1 + Real.log (n : ℝ))) (event2Thresh n r)
                (hinc r) (hshort r) hlong hwm hwMax_pos hM_pos hinc_sc_pos hpair hthresh_ge
              have hexp_val : event2Thresh n r / (wMaxConst * plan.increment r) =
                  30 * (1 + Real.log (n : ℝ)) := by
                unfold event2Thresh
                dsimp only [plan]
                have hinc_pos' : 0 < (certifiedPlan cutoff0 eta0 n).increment r := hinc_pos
                have hwm0 : wMaxConst ≠ 0 := wMaxConst_pos.ne'
                field_simp [hinc_pos'.ne', hwm0]
              rw [hexp_val] at hch
              have hbase_nn : 0 ≤ Real.exp 1 * ((sc₀ n).increment r ^ 2 *
                  (activeCodegConst * (1 + Real.log (n : ℝ)))) / event2Thresh n r := by
                unfold event2Thresh
                exact div_nonneg (mul_nonneg (Real.exp_nonneg _) (mul_nonneg (sq_nonneg _) hM_pos.le))
                  (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) wMaxConst_pos.le) hinc_nn) (by linarith))
              have hpow_le : (Real.exp 1 * ((sc₀ n).increment r ^ 2 *
                    (activeCodegConst * (1 + Real.log (n : ℝ)))) / event2Thresh n r) ^
                    (30 * (1 + Real.log (n : ℝ))) ≤
                  (Real.exp (-1)) ^ (30 * (1 + Real.log (n : ℝ))) :=
                Real.rpow_le_rpow hbase_nn hratio_le (by linarith)
              refine hlt_le.trans (hch.trans (hpow_le.trans ?_))
              rw [← Real.exp_mul]
              have hle_exp : Real.exp (-1 * (30 * (1 + Real.log (n : ℝ)))) ≤
                  Real.exp (Real.log (n : ℝ) * (-30 : ℝ)) :=
                Real.exp_le_exp.mpr (by linarith)
              exact hle_exp.trans_eq (by rw [← Real.rpow_def_of_pos hn_pos])
            · have hinc0 : plan.increment r = 0 := le_antisymm (not_lt.mp hinc_pos) hinc_nn
              have hsc0 : (sc₀ n).increment r = 0 := by rwa [← NibbleMedLineGamma.certifiedPlan_increment_eq n r]
              have hzero_sc : ∀ bits, WeightedBernoulliChernoff.score (event2Weight (sc₀ n) r st w) bits = 0 := by
                intro bits; unfold WeightedBernoulliChernoff.score
                refine Finset.sum_eq_zero fun u _ => ?_
                have hw0 : event2Weight (sc₀ n) r st w u = 0 := by
                  unfold event2Weight; split_ifs
                  · refine Finset.sum_eq_zero fun x _ => by unfold sampling; simp [hsc0]
                  · rfl
                simp [hw0]
              have hzero_th : event2Thresh n r = 0 := by
                unfold event2Thresh
                have hinc0' : (certifiedPlan cutoff0 eta0 n).increment r = 0 := hinc0
                simp [hinc0']
              have hsum0 : (∑ bits : (sc₀ n).grid → Bool, roundLaw (sc₀ n) r st bits *
                  (if event2Thresh n r < WeightedBernoulliChernoff.score (event2Weight (sc₀ n) r st w) bits
                   then (1 : ℝ) else 0)) = 0 := by
                refine Finset.sum_eq_zero fun bits _ => by simp [hzero_sc bits, hzero_th]
              rw [hsum0]; exact Real.rpow_nonneg hn_pos.le _
          · rw [ite_eq_right ho]
            exact Real.rpow_nonneg hn_pos.le _
        have hL_card : (L.card : ℝ) ≤ (n : ℝ) := by
          have hsub_L : L ⊆ lineVertices (RawNibbleTarget.grid n) v d := by
            intro u hu
            simp only [L, lineVertices, Finset.mem_filter, Finset.mem_inter] at hu ⊢
            exact ⟨hplan_grid ▸ hu.1.1, hu.2⟩
          obtain ⟨_, hd_prim, hd_pos, _⟩ := shortDirection_data hd
          have hcard_n : (lineVertices (RawNibbleTarget.grid n) v d).card ≤ n := by
            have h1 := PrimitiveLineHitting.line_grid_card_mul_step_lt v d n
              (lineVertices (RawNibbleTarget.grid n) v d) hd_prim
              (by simpa [PrimitiveLineHarmonic.step, directionSize] using hd_pos)
              (fun p hp => (RawNibbleTarget.mem_grid_iff n p).mp (Finset.mem_filter.mp hp).1)
              (fun p hp => (Finset.mem_filter.mp hp).2)
            have h1N : (lineVertices (RawNibbleTarget.grid n) v d).card * directionSize d <
                n + directionSize d := by
              have h1' : ((lineVertices (RawNibbleTarget.grid n) v d).card : ℤ) * (directionSize d : ℤ) <
                  (n : ℤ) + (directionSize d : ℤ) := by
                simpa [PrimitiveLineHarmonic.step, directionSize] using h1
              omega
            by_contra! hgt
            have : (n + 1) * directionSize d ≤ (lineVertices (RawNibbleTarget.grid n) v d).card * directionSize d :=
              Nat.mul_le_mul_right _ hgt
            nlinarith
          exact_mod_cast (Finset.card_le_card hsub_L).trans hcard_n
        calc
          _ ≤ ∑ w ∈ L, (n : ℝ) ^ (-30 : ℝ) := hswap.trans (Finset.sum_le_sum hper_w)
          _ = (L.card : ℝ) * (n : ℝ) ^ (-30 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (n : ℝ) * (n : ℝ) ^ (-30 : ℝ) :=
              mul_le_mul_of_nonneg_right hL_card (Real.rpow_nonneg hn_pos.le _)
      · have hgood1 : ∀ bits : (sc₀ n).grid → Bool, good2 (r + 1) (transition (sc₀ n) r st bits) := by
          intro bits r' hr' hr't
          dsimp only
          intro hgp' hP0' hcard' w hwL ho'
          by_cases hr_lt : r' < r
          · have hdec_eq := decode_transition_eq_of_lt (sc₀ n) r st bits hr_lt
            have hrun_eq := run_decode_transition_eq_of_le (sc₀ n) r st bits (Nat.le_of_lt hr_lt)
            simpa only [hdec_eq, hrun_eq] using
              hgr r' hr_lt hr't (by rwa [hrun_eq] at hgp') (by rwa [hrun_eq] at hP0')
                (by rwa [hrun_eq] at hcard') w hwL (by rwa [hrun_eq] at ho')
          · have hr_eq : r' = r := by omega
            subst r'
            have hrun_r : run (sc₀ n) (decode (transition (sc₀ n) r st bits)) r = st := by
              rw [run_decode_transition_eq_of_le (sc₀ n) r st bits le_rfl,
                reachable_replay (sc₀ n) r st hreach]
            rw [hrun_r] at hgp' hP0' hcard'
            exact absurd ⟨hgp', hP0', hcard'⟩ hpre
        have hzero : (∑ bits : (sc₀ n).grid → Bool, roundLaw (sc₀ n) r st bits *
            (if good2 (r + 1) (transition (sc₀ n) r st bits) then (0 : ℝ) else 1)) = 0 := by
          refine Finset.sum_eq_zero fun bits _ => by simp [hgood1 bits]
        rw [hzero]; positivity
    · rw [ite_eq_right hrt]
      have hgood1 : ∀ bits : (sc₀ n).grid → Bool, good2 (r + 1) (transition (sc₀ n) r st bits) := by
        intro bits r' hr' hr't
        dsimp only
        intro hgp' hP0' hcard' w hwL ho'
        have hr_lt : r' < r := by omega
        have hdec_eq := decode_transition_eq_of_lt (sc₀ n) r st bits hr_lt
        have hrun_eq := run_decode_transition_eq_of_le (sc₀ n) r st bits (Nat.le_of_lt hr_lt)
        simpa only [hdec_eq, hrun_eq] using
          hgr r' hr_lt hr't (by rwa [hrun_eq] at hgp') (by rwa [hrun_eq] at hP0')
            (by rwa [hrun_eq] at hcard') w hwL (by rwa [hrun_eq] at ho')
      have hzero : (∑ bits : (sc₀ n).grid → Bool, roundLaw (sc₀ n) r st bits *
          (if good2 (r + 1) (transition (sc₀ n) r st bits) then (0 : ℝ) else 1)) = 0 := by
        refine Finset.sum_eq_zero fun bits _ => by simp [hgood1 bits]
      rw [hzero]
  have hge := expectationFrom_allPrefixesGood_ge (sc₀ n) good2
    (fun r => if r < t + 1 then (n : ℝ) * (n : ℝ) ^ (-30 : ℝ) else 0)
    (fun r => by split_ifs <;> positivity) hinc hshort hstep (t + 1) hgood0
  have hle_comp : expectationFrom (sc₀ n)
        (fun out => if g3shortEx2 n t v d out then (1 : ℝ) else 0) (t + 1) 0 initial ≤
      1 - expectationFrom (sc₀ n) (fun out => if good2 (t + 1) out then (1 : ℝ) else 0)
        (t + 1) 0 initial := by
    have h1 := expectationFrom_one (sc₀ n) (t + 1) 0 initial
    have hsum_le1 : expectationFrom (sc₀ n)
        (fun out => (if g3shortEx2 n t v d out then (1 : ℝ) else 0) +
          (if good2 (t + 1) out then (1 : ℝ) else 0)) (t + 1) 0 initial ≤
        expectationFrom (sc₀ n) (fun _ => (1 : ℝ)) (t + 1) 0 initial := by
      apply expectationFrom_le_of_reachable (sc₀ n) _ _ (t + 1) 0 initial
        (fun j _ _ => hinc j) (fun j _ _ => hshort j) (fun _ => zero_le_one)
      intro out _
      by_cases he : g3shortEx2 n t v d out
      · have hng : ¬ good2 (t + 1) out := by
          intro hg
          obtain ⟨r, hrt, hgp, hP0, hcard, w, hwL, ho, hgt_th⟩ := he
          have hle := hg r (Nat.lt_succ_of_le hrt) (Nat.lt_succ_of_le hrt) hgp hP0 hcard w hwL ho
          linarith
        simp [he, hng]
      · rw [ite_eq_right he, zero_add]
        split_ifs <;> norm_num
    rw [SubPoissonMomentClosures.expectationFrom_add, h1] at hsum_le1
    linarith
  have hsum_bd : (∑ r ∈ Finset.range (t + 1),
      if r < t + 1 then (n : ℝ) * (n : ℝ) ^ (-30 : ℝ) else 0) ≤
      (R₀ n : ℝ) * (n : ℝ) * (n : ℝ) ^ (-30 : ℝ) := by
    have heq : (∑ r ∈ Finset.range (t + 1),
        if r < t + 1 then (n : ℝ) * (n : ℝ) ^ (-30 : ℝ) else 0) =
        ((t + 1 : ℕ) : ℝ) * ((n : ℝ) * (n : ℝ) ^ (-30 : ℝ)) := by
      calc
        _ = ∑ _r ∈ Finset.range (t + 1), ((n : ℝ) * (n : ℝ) ^ (-30 : ℝ)) :=
            Finset.sum_congr rfl fun r hr => by rw [ite_eq_left (Finset.mem_range.mp hr)]
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [heq, mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show t + 1 ≤ R₀ n by omega)) (by positivity)
  linarith [hge, hle_comp, hsum_bd]

end BitExposureMartingale

end NibbleG3shortBitExposure

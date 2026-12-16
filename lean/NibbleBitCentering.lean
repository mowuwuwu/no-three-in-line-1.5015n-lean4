import NibbleBitRoundLaw

open RawNibbleProcess RawNibbleLaw NibbleGammaSystem BernoulliDoobExposure PrefixBernoulli
open NibbleBitExposure NibbleBitRoundLaw
open scoped BigOperators

namespace NibbleBitCentering

noncomputable def roundExposurePath (sc : Schedule) {k : ℕ} (order : Fin k ≃ sc.grid) (hk : 0 < k)
    (active : ℕ → ExposureState sc → Bool) (score : ℕ → State → (sc.grid → Bool) → ℝ)
    (q : ℕ) (st : ExposureState sc) (x : sc.grid → Bool) : ℕ → ExposureState sc
  | 0 => st
  | j + 1 => bitAdvance sc order hk active score (k * q + j)
      (roundExposurePath sc order hk active score q st x j) x

private theorem path_state_before (sc : Schedule) {k : ℕ} (order : Fin k ≃ sc.grid) (hk : 0 < k)
    (active : ℕ → ExposureState sc → Bool) (score : ℕ → State → (sc.grid → Bool) → ℝ)
    (q : ℕ) (st : ExposureState sc) (x : sc.grid → Bool) {j : ℕ} (hj : j < k) :
    (roundExposurePath sc order hk active score q st x j).state = st.state := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hm : (k * q + j) % k = j := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    simp only [roundExposurePath, bitAdvance, hm, show j + 1 ≠ k by omega, ite_false]
    exact ih (by omega)

private theorem path_bits_agree (sc : Schedule) {k : ℕ} (order : Fin k ≃ sc.grid) (hk : 0 < k)
    (active : ℕ → ExposureState sc → Bool) (score : ℕ → State → (sc.grid → Bool) → ℝ)
    (q : ℕ) (st : ExposureState sc) (x : sc.grid → Bool) {j : ℕ} (hj : j ≤ k) :
    ∀ i ∈ prefixSet order j, (roundExposurePath sc order hk active score q st x j).bits i = x i := by
  induction j with
  | zero => simp [prefixSet]
  | succ j ih =>
    have hjk : j < k := by omega
    have hm : (k * q + j) % k = j := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hjk]
    rw [prefix_succ order hjk]
    intro i hi
    rcases Finset.mem_insert.mp hi with h | h
    · subst i
      simp [roundExposurePath, bitAdvance, NibbleBitExposure.coordinate, hm]
    · have hne : i ≠ order ⟨j, hjk⟩ := by
        intro he
        simpa [he, prefixSet] using h
      simp only [roundExposurePath, bitAdvance, NibbleBitExposure.coordinate, hm, Function.update_of_ne hne]
      exact ih hjk.le i h

private theorem reveal_centered {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
    (s : Finset ι) (a : ι → Bool) (i : ι) (hi : i ∉ s) (b : Bool) (f : (ι → Bool) → ℝ) :
    expectation p (insert i s) (Function.update a i b) f - expectation p s a f =
      (bit b - p i) * gap p s a i f := by
  change onBit p s a i b f - expectation p s a f = _
  rw [expectation_split p s a hi f]
  cases b <;> simp [bit, gap] <;> ring

/-- On a round with no predictable stop, the actual vertex-level centered
increments telescope to the original score minus its conditional mean. -/
theorem roundExposurePath_value (sc : Schedule) {k : ℕ} (order : Fin k ≃ sc.grid) (hk : 0 < k)
    (active : ℕ → ExposureState sc → Bool) (score : ℕ → State → (sc.grid → Bool) → ℝ)
    (q : ℕ) (st : ExposureState sc) (x : sc.grid → Bool)
    (hactive : ∀ j < k, active (k * q + j) (roundExposurePath sc order hk active score q st x j) = true) :
    (roundExposurePath sc order hk active score q st x k).value = st.value +
      (score q st.state x - ∑ y : sc.grid → Bool, roundLaw sc q st.state y * score q st.state y) := by
  let path := roundExposurePath sc order hk active score q st x
  let p := roundProbs sc q st.state
  let f := score q st.state
  have hval (j : ℕ) (hj : j ≤ k) : (path j).value = st.value +
      (expectation p (prefixSet order j) (path j).bits f - expectation p ∅ st.bits f) := by
    induction j with
    | zero => simp [path, roundExposurePath, prefixSet]
    | succ j ih =>
      have hjk : j < k := by omega
      have hm : (k * q + j) % k = j := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hjk]
      have hd : (k * q + j) / k = q := by rw [Nat.mul_add_div hk, Nat.div_eq_of_lt hjk, Nat.add_zero]
      let i := order ⟨j, hjk⟩
      have hi : i ∉ prefixSet order j := by simp [i, prefixSet]
      have hs : (path j).state = st.state := path_state_before sc order hk active score q st x hjk
      have ht : active (k * q + j) (path j) = true := hactive j hjk
      have hv : (path (j + 1)).value = (path j).value +
          (bit (x i) - p i) * gap p (prefixSet order j) (path j).bits i f := by
        change (bitAdvance sc order hk active score (k * q + j) (path j) x).value = _
        simp only [bitAdvance, hd, hm, NibbleBitExposure.coordinate, revealed, hs, ht,
          BernoulliVariance.increment, ite_true]
        rfl
      have hb : (path (j + 1)).bits = Function.update (path j).bits i (x i) := by
        change (bitAdvance sc order hk active score (k * q + j) (path j) x).bits = _
        simp only [bitAdvance, NibbleBitExposure.coordinate, hm]
        rfl
      rw [hv, ← reveal_centered p _ _ i hi (x i) f, ← hb, ← prefix_succ order hjk]
      rw [ih hjk.le]
      ring
  have hb : (path k).bits = x := by
    funext i
    exact path_bits_agree sc order hk active score q st x le_rfl i (by simp [prefix_full])
  have h := hval k le_rfl
  rw [prefix_full, hb, expectation_full, expectation_empty] at h
  simpa only [roundLaw_eq_law, p, f] using h

/-- The endpoint of a realized coordinate path is the actual round update. -/
theorem roundExposurePath_state (sc : Schedule) {k : ℕ} (order : Fin k ≃ sc.grid) (hk : 0 < k)
    (active : ℕ → ExposureState sc → Bool) (score : ℕ → State → (sc.grid → Bool) → ℝ)
    (q : ℕ) (st : ExposureState sc) (x : sc.grid → Bool) :
    (roundExposurePath sc order hk active score q st x k).state = transition sc q st.state x := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hj : j < j + 1 := Nat.lt_succ_self j
  have hm : ((j + 1) * q + j) % (j + 1) = j := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  have hd : ((j + 1) * q + j) / (j + 1) = q := by
    rw [Nat.mul_add_div hk, Nat.div_eq_of_lt hj, Nat.add_zero]
  have hx : (roundExposurePath sc order hk active score q st x (j + 1)).bits = x := by
    funext i
    exact path_bits_agree sc order hk active score q st x le_rfl i (by simp [prefix_full])
  simp only [roundExposurePath, bitAdvance] at hx
  simp only [roundExposurePath, bitAdvance, hm, hd, ite_true, Subtype.coe_mk]
  rw [path_state_before sc order hk active score q st x hj]
  exact congrArg (transition sc q st.state) hx

theorem accumulated_drift_le (obs reference value : ℕ → ℝ) (drift error : ℕ → ℝ) (R : ℕ)
    (hinit : value 0 = obs 0 - reference 0)
    (hstep : ∀ q < R, obs (q + 1) - reference (q + 1) = value (q + 1) - value q +
      (obs q - reference q) + drift q)
    (herr : ∀ q < R, |drift q| ≤ error q) :
    |obs R - reference R - value R| ≤ ∑ q ∈ Finset.range R, error q := by
  induction R with
  | zero => simp [hinit]
  | succ R ih =>
    have htel : obs (R + 1) - reference (R + 1) - value (R + 1) =
        (obs R - reference R - value R) + drift R := by
      linarith only [hstep R (Nat.lt_succ_self R)]
    rw [htel, Finset.sum_range_succ]
    exact (abs_add_le _ _).trans (add_le_add
      (ih (fun q hq => hstep q (Nat.lt_succ_of_lt hq)) (fun q hq => herr q (Nat.lt_succ_of_lt hq)))
      (herr R (Nat.lt_succ_self R)))

private theorem path_variation_eq (sc : Schedule) {k : ℕ} (order : Fin k ≃ sc.grid) (hk : 0 < k)
    (active : ℕ → ExposureState sc → Bool) (score : ℕ → State → (sc.grid → Bool) → ℝ)
    (q : ℕ) (st : ExposureState sc) (x : sc.grid → Bool) (m : ℕ) (hm : m ≤ k) :
    let path := roundExposurePath sc order hk active score q st x
    let p := roundProbs sc q st.state
    let i := fun j => NibbleBitExposure.coordinate order hk (k * q + j)
    (path m).variation = st.variation + ∑ j ∈ Finset.range m,
      if active (k * q + j) (path j) then p (i j) * (1 - p (i j)) *
        gap p (prefixSet order j) (path j).bits (i j) (score q st.state) ^ 2 else 0 := by
  intro path p i
  induction m with
  | zero => simp [path, roundExposurePath]
  | succ m ih =>
    have hmk : m < k := by omega
    have hd : (k * q + m) / k = q := by rw [Nat.mul_add_div hk, Nat.div_eq_of_lt hmk, Nat.add_zero]
    have hr : (k * q + m) % k = m := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hmk]
    have hs : (path m).state = st.state := path_state_before sc order hk active score q st x hmk
    have he : (path (m + 1)).variation = (path m).variation +
      (if active (k * q + m) (path m) then p (i m) * (1 - p (i m)) *
        gap p (prefixSet order m) (path m).bits (i m) (score q st.state) ^ 2 else 0) := by
      change (bitAdvance sc order hk active score (k * q + m) (path m) x).variation = _
      simp only [bitAdvance, hd, hr, revealed, hs]
      rfl
    rw [he, ih hmk.le, Finset.sum_range_succ, add_assoc]

/-- The single-round predictable budget controls the variation actually
stored by the vertex-exposure process on that realized round. -/
theorem roundExposurePath_variation_le (sc : Schedule) {k : ℕ}
    (order : Fin k ≃ sc.grid) (hk : 0 < k)
    (active : ℕ → ExposureState sc → Bool) (score : ℕ → State → (sc.grid → Bool) → ℝ)
    (q : ℕ) (st : ExposureState sc) (x : sc.grid → Bool)
    (tight good : (sc.grid → Bool) → Prop) [DecidablePred tight] [DecidablePred good]
    (base : ℕ → ℝ) (cost : ℕ → (sc.grid → Bool) → ℝ) (M rare S : ℝ)
    (hM : 0 ≤ M) (hrare : 0 ≤ rare) (hinc : 0 ≤ sc.increment q) (hshort : ∀ v, 0 ≤ sc.shortSurvival q v)
    (hbase : ∀ j, 0 ≤ base j) (hcost : ∀ j y, 0 ≤ cost j y) (hsub : ∀ y, tight y → good y)
    (hflip : ∀ i y, |score q st.state (Function.update y i true) - score q st.state (Function.update y i false)| ≤ M)
    (htight : ∀ j < k, ∀ y, tight y →
      let i := NibbleBitExposure.coordinate order hk (k * q + j)
      |score q st.state (Function.update y i true) - score q st.state (Function.update y i false)| ≤ base j + cost j y) :
    let path := roundExposurePath sc order hk active score q st x
    let p := roundProbs sc q st.state
    let i := fun j => NibbleBitExposure.coordinate order hk (k * q + j)
    (∀ j < k, active (k * q + j) (path j) =
      DoobRoundFreedman.activeBefore p (prefixSet order) tight rare j (path j).bits) →
    (∑ j ∈ Finset.range k, if active (k * q + j) (path j) then
      p (i j) * (base j + expectation p (prefixSet order j) (path j).bits (fun y => if good y then cost j y else 0))
      else 0) ≤ S →
    (path k).variation ≤ st.variation + M * (S + (k : ℝ) * (M * rare)) := by
  intro path p i ha hS
  have hfresh : ∀ j < k, i j ∉ prefixSet order j := by
    intro j hj
    simpa [i, NibbleBitExposure.coordinate, Nat.mul_add_mod, Nat.mod_eq_of_lt hj, prefixSet]
  have hS' : (∑ j ∈ Finset.range k, if DoobRoundFreedman.activeBefore p (prefixSet order) tight rare j (path j).bits then
      p (i j) * (base j + expectation p (prefixSet order j) (path j).bits (fun y => if good y then cost j y else 0))
      else 0) ≤ S := by
    convert hS using 1
    exact Finset.sum_congr rfl fun j hj => by rw [ha j (Finset.mem_range.mp hj)]
  have hv := DoobWeightedVariation.stopped_variation_le p (prefixSet order) i (fun j => (path j).bits)
    tight good (score q st.state) base cost k M rare S hM hrare
    (roundProbs_nonneg sc q st.state hinc hshort st.nonneg) (roundProbs_le_one sc q st.state)
    hfresh hbase hcost hsub hflip htight hS'
  rw [path_variation_eq sc order hk active score q st x k le_rfl]
  apply add_le_add_right
  refine le_trans (le_of_eq ?_) hv
  exact Finset.sum_congr rfl fun j hj => by rw [ha j (Finset.mem_range.mp hj)]

end NibbleBitCentering

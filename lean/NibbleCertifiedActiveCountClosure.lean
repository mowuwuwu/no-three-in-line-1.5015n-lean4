import NibbleAggregatePlanClosure
import NibbleFirstFailureUnion
import NibbleG4FirstFailure
import NibbleBitTail
import NibbleBitCentering
import NibbleCertifiedLongExposure
import NibbleCertifiedMedHitTail
import NibbleConcreteG2Closure
import NibbleConcreteEventOneClosure
import NibbleG4FreedmanRates
import NibbleRound0Codegree
import NibbleLongHarmonicObservables
import NibbleClockHorizonClosure
import NibbleMedLineGamma
import NibbleG1aEventOne
import NibbleCertifiedG4MedClosure
import NibbleG1G2OverlapClosure
import NibbleYovG2LineClosure

-- `shortDirections cutoff0` 的成员类型会让 linter `constructorNameAsVariable`
-- 在遍历该巨大 Finset 类型时栈溢出；该 linter 与证明内容无关。
-- 这两个选项必须写在 `namespace` 之前，写在 namespace 内对 linter 不生效。
set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false
set_option maxHeartbeats 1200000

/-! Instantiates the joint good event `(G1)–(G4)` plus the §4.6 active-count and
conflict-weight obligations on `certifiedSchedule cutoff0 eta0 n`, and feeds them to
`NibbleAggregatePlanClosure.certified_target_of_active_counts`.

The two §4.6 payloads are deliberately part of the good event:

* `P0` is `activeCompensatedCount n t s (errOf n)`. Its `hittingWeight` two-sided
  estimate is exactly the `𝒩_q` martingale conclusion of §4.6 of the manuscript
  (`𝒩_q(0) = |R_s ∩ G_n| / n = μ`), so the definition is faithful and only the
  proof is missing.
* `P1` is the conflict-weight bound `D + Q ≤ Cw · log n`. Its two halves are the
  deterministic active-neighbourhood estimate of Proposition 4.4 Step 1, which
  follows from `(G3)` and `(G4)` alone — no new probability input.

Consequently `hCounts` and `hWeights` are direct reads of the good event, and the
whole cost is transferred to `hBad`. -/

open GridLineSupports RawNibbleProcess RawNibbleLaw NibbleClockWeights NibbleDirectionSupports
open CertificateScheduleSetup NibbleConcreteInstantiation NibbleConcreteG1G2G3G4Defs
open CertificateLeafPartition CertificateRectangleSchedule NibblePlanBounds
open NibbleGammaEventOne NibbleGammaSystem NibbleMedInputs NibbleMedFirstHitLoad
open NibbleMedSupermartingale NibbleClosuresG2Conflict NibbleCertifiedG4Closure
open NibbleCertifiedG4Active NibbleCertifiedLongExposure NibbleCertifiedDiscreteRadon
open NibbleLongHarmonicObservables NibbleClockHorizonClosure
open NibbleCertifiedLineLoad NibbleConcreteEventOneClosure NibbleConcreteG2Closure
open NibbleConcreteG3G4Closure NibbleG4FirstFailure NibbleFirstFailureUnion
open NibbleAggregateClosure NibbleAggregatePlanClosure NibbleReachableExpectation
open NibbleAsymptoticRates NibbleReplayHistory NibbleMedLineGamma NibbleG1aEventOne
open NibbleCertifiedG4MedClosure NibbleG1G2OverlapClosure NibbleYovG2LineClosure
open PrimitiveLineDivisors SubPoissonDominance SubPoissonMomentClosures Filter
open scoped BigOperators Classical Topology

namespace NibbleCertifiedActiveCountClosure

/-- Same abbreviation as the private one in `NibbleAggregatePlanClosure`, so the
goal types are definitionally equal. -/
private noncomputable abbrev sc₀ (n : ℕ) : Schedule := certifiedSchedule cutoff0 eta0 n

private noncomputable abbrev R₀ (n : ℕ) : ℕ := certifiedRounds eta0 n

attribute [local irreducible] certifiedSchedule
attribute [local irreducible] orderedPieces fullLeaves StaticDensityCertificate.matrix
attribute [local irreducible] stages subdividedStages shortDirections

/-- The per-round error envelope of §4.2 of the manuscript.

The manuscript sets `e_q := n^(-0.15 η) · exp(C_gron · Λ_q)` with `Λ_q ≤ K B`
constant in `n`, so `n^(-0.15 η) ≤ e_q ≤ n^(-0.14 η)` for all sufficiently large
`n` and all rounds `q`. The `𝒩_q` martingale of §4.6 concludes
`𝒩_q(q-1) = (1 ± e_{q-1}) · Area(R_{(q)}) · n`, so the per-round relative error is
`e_q`, not a fixed power such as `n^(-1/8)`.

`errOf n := n^(-0.14 · eta0)` is the upper end of that two-sided range, so it
uniformly dominates `e_q` for every round. With `eta0 = 1/1000` this is
`n^(-0.00014)`; it is far weaker than the previous `n^(-1/8)`, which no argument in
the manuscript supports. `Tendsto errOf atTop (𝓝 0)` still holds, so
`certified_target_of_active_counts` is unchanged. -/
noncomputable def errOf (n : ℕ) : ℝ := (n : ℝ) ^ (-(0.14 * eta0))

theorem errOf_nonneg (n : ℕ) : 0 ≤ errOf n := Real.rpow_nonneg (Nat.cast_nonneg n) _

theorem errOf_tendsto_zero : Tendsto errOf atTop (𝓝 0) :=
  tendsto_natCast_rpow_neg_atTop (by norm_num [eta0])

/-- The manuscript's per-round envelope `e_q` is dominated by `errOf n` once
`n` is large enough, because `exp(C_gron · Λ_q) ≤ n^(0.01 η)` and
`n^(-0.15 η) · n^(0.01 η) = n^(-0.14 η)`. -/
theorem manuscript_error_le_errOf {n : ℕ} (hn : 1 ≤ n) {e : ℝ}
    (he : (n : ℝ) ^ (-(0.15 * eta0)) ≤ e) :
    (n : ℝ) ^ (-(0.15 * eta0)) ≤ errOf n := by
  unfold errOf
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hmono : (n : ℝ) ^ (-(0.15 * eta0)) ≤ (n : ℝ) ^ (-(0.14 * eta0)) := by
    refine Real.rpow_le_rpow_of_exponent_le hnR ?_
    norm_num [eta0]
  exact hmono

/-- `errOf n ≤ 1` for `n ≥ 1`, the hypothesis `plan_mean_lower` and
`active_weight_le_two_side` need. -/
theorem errOf_le_one {n : ℕ} (hn : 1 ≤ n) : errOf n ≤ 1 := by
  unfold errOf
  exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by norm_num [eta0])

/-! ### The seven components of the joint good event -/

/-- (G1a) Point-line hitting cap on `codedChecks (sc₀ n).grid (sc₀ n).grid`.

In the naive `eventOneChecks` / `eventOneLine` formulation, any triple with `w ∈ line`
collapsed `hittingVertices grid w line` to `grid.erase w` (witnessed by `w` itself,
see `NibbleG1aEventOne.hittingVertices_eq_erase_of_mem`), and `a = b` made `det a a x = 0`
identically. Using `codedChecks grid grid` (`j.1 ∉ codedTrace grid j.2.1 j.2.2`)
enforces that the center `w = j.1` lies strictly outside the trace, and maps repeated
endpoints `a = b` to the singleton trace `{a}`.

**Time index.** `s.raw` is `W_{≤ t}` (the pre-sampling state at round `t`), so
`hittingWeight (sc₀ n) t s (hittingVertices …)` is the manuscript's weighted quantity
`H*(w, L; t, R_t) = Σ_{u ∈ H(w,L) ∩ O_t ∩ R_t} 1 / (n Z_t(u)) ≤ n^(η/20)`. Event 1
consumes this pre-sampling cap to bound the post-sampling round-`t` draw intersection
`|(drawn (sc₀ n) t s …) ∩ H(w, L)| > n^(η/10) − 1`, controlling the `C_{t+1} ≤ n^(η/10)`
cumulative count without circularity. -/
def G1a (n t : ℕ) (s : State) : Prop :=
  ∀ j ∈ codedChecks (sc₀ n).grid (sc₀ n).grid,
    hittingWeight (sc₀ n) t s
      (hittingVertices (sc₀ n).grid j.1 (codedTrace (sc₀ n).grid j.2.1 j.2.2)) ≤
        (n : ℝ) ^ (eta0 / 20)

/-- (G1b) Medium-direction hit-count cap. This is the `threshold` input of
`NibbleCertifiedMedHitTail.medium_hit_count_tail_le`.

**Time index.** `s.raw` is `W_{≤ t}`, so this counts the lines `L ∋ v` with
`cutoff0 < a(L) ≤ aStar0 n` and `|(L \ {v}) ∩ W_{≤ t}| ≥ 1`, i.e. the manuscript's
`N_med(v; t)` restricted to the medium window `A_0 < a(L) ≤ a_*`. The manuscript's
(G1) bounds it by `30 B n^(η/4)`, and §4.3 proves
`Pr(N_med(v; q) ≥ 30 B n^(η/4), τ ≥ q) ≤ exp(-2 B n^(η/4)) ≤ n^(-20)`.

The previous threshold `n^(η/20)` is strictly stronger than the manuscript's
`30 B n^(η/4)` and has no derivation there, so it is replaced by the manuscript
constant `medCap`. The old `n^(η/20)` also failed the `occupied_floor_sum_le`
pairing with `g3Floor n = n^(-η/20)` in the exponent bookkeeping of §4.4, whereas
`30 B n^(η/4)` pairs with the manuscript's floor `e_q · n^(-η/4)`. -/
noncomputable def medCap (n : ℕ) : ℝ := 30 * B0 * (n : ℝ) ^ (eta0 / 4)

theorem medCap_nonneg (n : ℕ) : 0 ≤ medCap n :=
  mul_nonneg (mul_nonneg (by norm_num) B0_nonneg) (Real.rpow_nonneg (Nat.cast_nonneg n) _)

def G1b (n t : ℕ) (s : State) : Prop :=
  ∀ v ∈ RawNibbleTarget.grid n,
    (((shortDirections (aStar0 n)).filter (fun d =>
        cutoff0 < directionSize d ∧
        (lineSupport (sc₀ n).grid v d ∩ s.raw).Nonempty)).card : ℝ) ≤
      medCap n

/-- (G2) Compensator lower bound on the active/future vertices `activeVertices n t`. -/
def G2 (n t : ℕ) (s : State) : Prop :=
  ∀ x ∈ activeVertices n t,
    (n : ℝ) ^ (-((249 : ℝ) / 250) - eta0 / 10) ≤ compensator (sc₀ n) t s x

/-- (G3) Medium-line `hittingWeight` cap with floor. The `k`/`floor` shapes are
the common `hG3` input of `medBlockers_sum_le_of_G3`, `sMed_radon_plan_log_tail_le`
and `medium_hit_count_tail_le`.

`g3K` and `g3Floor` are read off the manuscript's two-sided (G3):
`|Σ 1/(n Z_q(x)) − |L ∩ R_s| / (n ψ_eff)| ≤ (e_q / ψ_eff) · max(|L ∩ R_s| / n, n^(-η/4))`.
`NibbleMedInputs.harmonic_line_cap_of_g3` turns that into the affine bound
`H ≤ C(1+e) m + C e f` with `C = ψ_eff⁻¹`. For a medium line
`A_0 < a(L) ≤ a_*` on `{τ ≥ q}` the manuscript (§4.2, last paragraph) gives
`ψ_eff(L, q-1) = Γ_{q-1}(L) ∈ [1 − η²/10⁴, 1]`, so `C ≤ (1 − η²/10⁴)⁻¹ ≤ 1 + η/100`
for `η = eta0 = 1/1000`; and `e_q ≤ n^(-0.14 η)`, so `C (1 + e_q) ≤ 1 + η/100`.
The floor `C e_q n^(-η/4)` is the `f = n^(-η/4)` branch of the manuscript's `max`. -/
noncomputable def g3K : ℝ := 1 + eta0 / 100

noncomputable def g3Floor (n : ℕ) : ℝ := (n : ℝ) ^ (-(eta0 / 4))

theorem g3K_nonneg : 0 ≤ g3K := by norm_num [g3K, eta0]

theorem g3Floor_nonneg (n : ℕ) : 0 ≤ g3Floor n := Real.rpow_nonneg (Nat.cast_nonneg n) _

/-! ### Bridge from the manuscript's two-sided (G3) to the affine `G3` -/

/-- The lower bound on the manuscript's medium-line effective survival.
§4.2 last paragraph: for `A_0 < a(L) ≤ a_*`, on `{τ ≥ q}`,
`ψ_eff(L, q-1) = Γ_{q-1}(L) ∈ [1 − η²/10⁴, 1]`. -/
noncomputable def psiEffLower : ℝ := 1 - eta0 ^ 2 / 10 ^ 4

theorem psiEffLower_pos : 0 < psiEffLower := by norm_num [psiEffLower, eta0]

theorem psiEffLower_nonneg : 0 ≤ psiEffLower := psiEffLower_pos.le

theorem inv_psiEffLower_nonneg : 0 ≤ psiEffLower⁻¹ := inv_nonneg.mpr psiEffLower_nonneg

/-- `ψ_eff⁻¹ ≤ 1 + η/1000`. Since `ψ_eff ≥ 1 − η²/10⁴`, this is
`(1 − η²/10⁴)⁻¹ ≤ 1 + η/1000`, i.e. `1 ≤ (1 + η/1000)(1 − η²/10⁴)`, which is
`η/1000 − η²/10⁴ − η³/10⁷ ≥ 0`. -/
theorem inv_psiEffLower_le_one_add : psiEffLower⁻¹ ≤ 1 + eta0 / 1000 := by
  have hpos : 0 < psiEffLower := psiEffLower_pos
  have hK : 0 < 1 + eta0 / 1000 := by norm_num [eta0]
  rw [inv_le_comm₀ hpos hK]
  unfold psiEffLower
  norm_num [eta0]

/-- `ψ_eff⁻¹ ≤ 2`, the crude bound used for the floor term. -/
theorem inv_psiEffLower_le_two : psiEffLower⁻¹ ≤ 2 := by
  have h := inv_psiEffLower_le_one_add
  norm_num [eta0] at h
  linarith

theorem g3K_le_two : g3K ≤ 2 := by unfold g3K; norm_num [eta0]

/-- The manuscript's per-round envelope is eventually below `η/200`, which is the
smallness that turns `C (1 + e_q)` into `g3K = 1 + η/100`. -/
theorem eventually_errOf_le_eta0_div_200 :
    ∀ᶠ n in atTop, errOf n ≤ eta0 / 200 := by
  have hpos : (0 : ℝ) < eta0 / 200 := by norm_num [eta0]
  have hlim : Tendsto errOf atTop (𝓝 0) := errOf_tendsto_zero
  exact (hlim.eventually (gt_mem_nhds hpos)).mono fun _ h => h.le

/-- `ψ_eff⁻¹ · (1 + e_q) ≤ g3K`: the main-term coefficient produced by
`harmonic_line_cap_of_g3` on a medium line is at most `g3K = 1 + η/100` once
`e_q ≤ η/200`, because `(1 + η/1000)(1 + η/200) ≤ 1 + η/100`. -/
theorem mainCoef_le_g3K {n : ℕ} (hn : 1 ≤ n) {e : ℝ}
    (he0 : 0 ≤ e) (he1 : e ≤ eta0 / 200) :
    psiEffLower⁻¹ * (1 + e) ≤ g3K := by
  have hC := inv_psiEffLower_le_one_add
  have hC0 : 0 ≤ psiEffLower⁻¹ := inv_nonneg.mpr psiEffLower_nonneg
  have h1 : psiEffLower⁻¹ * (1 + e) ≤ (1 + eta0 / 1000) * (1 + eta0 / 200) := by
    refine mul_le_mul hC ?_ (by linarith) (by norm_num [eta0])
    linarith
  have h2 : (1 + eta0 / 1000) * (1 + eta0 / 200) ≤ g3K := by
    unfold g3K
    norm_num [eta0]
  linarith

/-- `ψ_eff⁻¹ · e_q · n^(-η/4) ≤ 2 · g3Floor n`: the floor produced by
`harmonic_line_cap_of_g3` on a medium line is at most `2 · n^(-η/4)`.
The manuscript's §4.4 Step 1 pairs `30 B n^(η/4)` medium directions with this
floor to get `O(n^(-0.14 η))`. -/
theorem floorCoef_le_two_g3Floor {n : ℕ} {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    psiEffLower⁻¹ * e * g3Floor n ≤ 2 * g3Floor n := by
  have hmul : psiEffLower⁻¹ * e ≤ 2 := by
    calc
      psiEffLower⁻¹ * e ≤ psiEffLower⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left he1 inv_psiEffLower_nonneg
      _ ≤ 2 := by linarith [inv_psiEffLower_le_two]
  calc
    psiEffLower⁻¹ * e * g3Floor n
      ≤ 2 * g3Floor n := mul_le_mul_of_nonneg_right hmul (g3Floor_nonneg n)

/-- When `0 ≤ e ≤ η/200`, `ψ_eff⁻¹ · e ≤ 2 · (η/200) ≤ 1`, so the floor term
`ψ_eff⁻¹ · e · g3Floor n` is at most `g3Floor n` itself. -/
theorem floorCoef_le_g3Floor {n : ℕ} {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ eta0 / 200) :
    psiEffLower⁻¹ * e * g3Floor n ≤ g3Floor n := by
  have hmul : psiEffLower⁻¹ * e ≤ 1 := by
    have h2 : psiEffLower⁻¹ * e ≤ 2 * (eta0 / 200) :=
      mul_le_mul inv_psiEffLower_le_two he1 he0 (by norm_num)
    have h1 : 2 * (eta0 / 200) ≤ 1 := by norm_num [eta0]
    linarith
  calc
    psiEffLower⁻¹ * e * g3Floor n
      ≤ 1 * g3Floor n := mul_le_mul_of_nonneg_right hmul (g3Floor_nonneg n)
    _ = g3Floor n := one_mul _

/-- **Strong G3 bridge (keeping the `e` factor in the floor term).**
Given `psiEffLower ≤ ψ` and `0 ≤ e ≤ η/200`, the manuscript's two-sided `(G3)`
deviation implies `H ≤ g3K * m + psiEffLower⁻¹ * e * g3Floor n`. -/
theorem g3_affine_of_manuscript_strong {n : ℕ} (hn : 1 ≤ n) {H m ψ e : ℝ}
    (hm : 0 ≤ m) (he0 : 0 ≤ e) (he1 : e ≤ eta0 / 200) (hψ : psiEffLower ≤ ψ)
    (hG3 : |H - m / ψ| ≤ (e / ψ) * max m (g3Floor n)) :
    H ≤ g3K * m + psiEffLower⁻¹ * e * g3Floor n := by
  have hψpos : 0 < ψ := lt_of_lt_of_le psiEffLower_pos hψ
  have hψinv : ψ⁻¹ ≤ psiEffLower⁻¹ := (inv_le_inv₀ hψpos psiEffLower_pos).mpr hψ
  have h := NibbleMedInputs.harmonic_line_cap_of_g3 hm hψpos he0
    (g3Floor_nonneg n) hψinv hG3
  have hmain := mainCoef_le_g3K hn he0 he1
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_right hmain hm) le_rfl)

/-- **The G3 bridge.** The manuscript's two-sided medium-line `(G3)`, with
`psiEffLower ≤ ψ` and `0 ≤ e ≤ η/200` (which holds for `errOf n` for all large `n` by
`eventually_errOf_le_eta0_div_200`), implies the exact affine `G3` shape
`H ≤ g3K * m + g3Floor n` used by `medBlockers_sum_le_of_G3`,
`sMed_radon_plan_log_tail_le`, and `medium_hit_count_tail_le`. -/
theorem g3_affine_of_manuscript {n : ℕ} (hn : 1 ≤ n) {H m ψ e : ℝ}
    (hm : 0 ≤ m) (he0 : 0 ≤ e) (he1 : e ≤ eta0 / 200) (hψ : psiEffLower ≤ ψ)
    (hG3 : |H - m / ψ| ≤ (e / ψ) * max m (g3Floor n)) :
    H ≤ g3K * m + g3Floor n := by
  have hstrong := g3_affine_of_manuscript_strong hn hm he0 he1 hψ hG3
  have hfl := floorCoef_le_g3Floor (n := n) he0 he1
  linarith

def G3 (n t : ℕ) (s : State) : Prop :=
  ∀ v ∈ RawNibbleTarget.grid n,
    ∀ d ∈ (shortDirections (aStar0 n)).filter (fun d => cutoff0 < directionSize d),
      (lineVertices (certifiedPlan cutoff0 eta0 n).grid v d ∩ s.raw).card ≤ 1 →
        hittingWeight (sc₀ n) t s
            (lineVertices (certifiedPlan cutoff0 eta0 n).grid v d) ≤
          g3K * ((lineVertices ((certifiedPlan cutoff0 eta0 n).grid ∩
              (certifiedPlan cutoff0 eta0 n).rectangle t) v d).card : ℝ) /
              (certifiedPlan cutoff0 eta0 n).side + g3Floor n

/-- Manuscript Proposition 4.5 / §4.2 line 306 two-sided deviation bound for
unsaturated medium-direction lines at `(n, t, s)`, using the true full-line
survival product `NibbleMedLineGamma.medLineGamma` (Lean step `t` corresponding
to manuscript round `t + 1`) in the denominator. -/
def manuscriptG3Deviation (n t : ℕ) (s : State) : Prop :=
  ∀ v ∈ RawNibbleTarget.grid n,
    ∀ d ∈ (shortDirections (aStar0 n)).filter (fun d => cutoff0 < directionSize d),
      (lineVertices (certifiedPlan cutoff0 eta0 n).grid v d ∩ s.raw).card ≤ 1 →
        |hittingWeight (sc₀ n) t s
              (lineVertices (certifiedPlan cutoff0 eta0 n).grid v d) -
            (((lineVertices ((certifiedPlan cutoff0 eta0 n).grid ∩
                (certifiedPlan cutoff0 eta0 n).rectangle t) v d).card : ℝ) /
              (certifiedPlan cutoff0 eta0 n).side) /
              medLineGamma (sc₀ n)
                (lineVertices (certifiedPlan cutoff0 eta0 n).grid v d) (decode s) t| ≤
          (errOf n / medLineGamma (sc₀ n)
              (lineVertices (certifiedPlan cutoff0 eta0 n).grid v d) (decode s) t) *
            max (((lineVertices ((certifiedPlan cutoff0 eta0 n).grid ∩
                (certifiedPlan cutoff0 eta0 n).rectangle t) v d).card : ℝ) /
                (certifiedPlan cutoff0 eta0 n).side)
              (g3Floor n)

/-- The constant floor budget shared with `eventually_compensator_exponent_budget`
and `NibbleCertifiedG4MedClosure.medFloorBound`. -/
noncomputable def floorBound : ℝ := medFloorBound

theorem floorBound_nonneg : 0 ≤ floorBound := medFloorBound_nonneg

/-- (G4) Medium and long exposure budgets on the active/future vertices `activeVertices n t`. -/
def G4 (n t : ℕ) (s : State) : Prop :=
  ∀ v ∈ activeVertices n t,
    NibbleG4FirstFailure.exposureOK n (sc₀ n) floorBound t s v

/-- Manuscript `(G1)` medium-range direction weighted hit sum threshold `40 * B0 + 2`
(accounting for deterministic short directions via `C_med = 40 B0 + 3`). -/
noncomputable def dmedCoef : ℝ := 40 * B0 + 2

/-- Conflict-weight constants. `dBound` and `qBound` split `Cw · log n`.

**Amplified to match the manuscript's Proposition 4.4 Step 1.** The previous
`CD = CQ = 4` was exactly the round-0 value and left no room for the two-sided
`(G3)`/`(G3short)` main coefficients, which carry `g3K = 1 + η/100` (medium) and
`g3ShortK = 2 · exp U_short` (short) in front of the discrete target.

The split is fixed by the two halves of Proposition 4.4 Step 1 and by the round-0
base case. At round 0 every compensator is `1`, so each ordered pair contributes
`1/n²`; the number of pairs is at most
`4 · n² · (1 + log n)` (grouping `z1` by `normalizedDirection w z1`, using
`PrimitiveLineHitting.line_grid_card_mul_step_lt` for the number of grid points on
one line and `NibbleMedDirectionBudget.shortDirections_shell_card_le` for the
number of directions per shell). Hence the round-0 codegree weight is at most
`4 · (1 + log n) ≤ CQ · (1 + log n) = qBound n`.

The sizes below are deliberately loose: `dBound n + qBound n ≤ Cw · log n` only
feeds the deletion error `2 · B0 · Cw · log n · n^(-η/5) → 0`, which is polynomial
in `Cw`. -/
noncomputable def CD : ℝ := 2 * g3K * dmedCoef + 16 * B0 + 2

noncomputable def CQ : ℝ := 32 * g3K ^ 2 + 16 + 2

noncomputable def Cw : ℝ := CD + 2 * CQ

theorem CD_nonneg : 0 ≤ CD := by
  unfold CD
  have hk : 0 ≤ g3K := g3K_nonneg
  have hd : 0 ≤ dmedCoef := by
    unfold dmedCoef
    linarith [B0_nonneg]
  exact add_nonneg (add_nonneg (mul_nonneg (mul_nonneg zero_le_two hk) hd)
    (mul_nonneg (by norm_num) B0_nonneg)) (by norm_num)

theorem CQ_nonneg : 0 ≤ CQ := by
  unfold CQ
  have hk : 0 ≤ g3K ^ 2 := sq_nonneg g3K
  linarith

theorem Cw_nonneg : 0 ≤ Cw := by
  unfold Cw
  exact add_nonneg CD_nonneg (mul_nonneg zero_le_two CQ_nonneg)

noncomputable def dBound (n : ℕ) : ℝ := CD * Real.log (n : ℝ)

noncomputable def qBound (n : ℕ) : ℝ := CQ * (1 + Real.log (n : ℝ))

theorem dBound_nonneg {n : ℕ} (hn : 1 ≤ n) : 0 ≤ dBound n := by
  unfold dBound
  exact mul_nonneg CD_nonneg (Real.log_nonneg (by exact_mod_cast hn))

theorem qBound_nonneg (n : ℕ) : 0 ≤ qBound n := by
  unfold qBound
  have h : 0 ≤ Real.log (n : ℝ) := by
    rcases eq_or_ne n 0 with rfl | hne
    · simp
    · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne)
  have h1 : 0 ≤ 1 + Real.log (n : ℝ) := by linarith
  exact mul_nonneg CQ_nonneg h1

theorem dBound_add_qBound {n : ℕ} (hn : 3 ≤ n) :
    dBound n + qBound n ≤ Cw * Real.log (n : ℝ) := by
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 1 ≤ Real.log (n : ℝ) := by
    have h3 : Real.log 3 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hnR
    have hgt : (1 : ℝ) < Real.log 3 := by
      have hexp : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp
    linarith
  unfold dBound qBound Cw
  have hCD : 0 ≤ CD := CD_nonneg
  have hCQ : 0 ≤ CQ := CQ_nonneg
  nlinarith


/-- (`Dmed`) Medium-range weighted direction hit sum `D_{A0 < a ≤ a_*} ≤ (40 B0 + 2) log n`. -/
def Dmed (n t : ℕ) (s : State) : Prop :=
  ∀ v ∈ RawNibbleTarget.grid n,
    (∑ d ∈ (shortDirections (aStar0 n)).filter (fun d => cutoff0 < directionSize d),
      (1 / (directionSize d : ℝ)) *
        NibbleMedSupermartingale.hitInd (lineSupport (sc₀ n).grid v d) s) ≤
      dmedCoef * Real.log (n : ℝ)

/-- (`G2line`) Tier-3 long-line `hittingWeight` cap on `g2Checks n`. -/
def G2line (n t : ℕ) (s : State) : Prop :=
  ∀ pq ∈ NibbleConcreteG2Closure.g2Checks n,
    aStar0 n < stepSize pq.1 pq.2 →
      hittingWeight (sc₀ n) t s (NibbleConcreteG2Closure.g2Line n pq) ≤
        (n : ℝ) ^ (-(eta0 / 8))

/-- (`Yov`) Off-axis shared-witness overlap cap on distinct pairs in `g2Checks n`. -/
def Yov (n t : ℕ) (s : State) : Prop :=
  ∀ pq ∈ NibbleConcreteG2Closure.g2Checks n,
    pq.1 ≠ pq.2 →
      ((NibbleG4OverlapDrift.rawOverlap (sc₀ n) s pq.1 pq.2).card : ℝ) ≤
        (n : ℝ) ^ (eta0 / 2)

/-- (`Dlong`) Manuscript (G4), third clause: the one-sided upper bound on the
long-line active degree, taken only over the current rectangle.

`longNeighborhoodWeight (sc₀ n) t s (aStar0 n) v` is `D_{>a_*}(v; t, R_t)`, and
`discreteLongNeighborhood` is its discrete target `D̂^{disc}_{>a_*}(v; R_t, R_t)`.
The manuscript notes that for `v ∈ W_{≤ t}` the left-hand side vanishes, so the
one-sided form holds for every active `v`. Source: manuscript §4.2 (`:308`). -/
def Dlong (n t : ℕ) (s : State) : Prop :=
  ∀ v ∈ activeVertices n t,
    longNeighborhoodWeight (sc₀ n) t s (aStar0 n) v ≤
      discreteLongNeighborhood (certifiedPlan cutoff0 eta0 n) (aStar0 n) v t +
        (n : ℝ) ^ (-(eta0 / 20))

/-- (`Qlong`) Manuscript (G4), second clause: two-sided concentration of the
two-horizon long-line pair degree, over future rectangle pairs and target horizons.

The first horizon is fixed at `t`, matching the manuscript's `Φ_{q*}` weight on
`w` only; `twoHorizonLongWeight_initial` gives the exact equality at `t = 0`.
Source: manuscript §4.2 (`:307`). -/
def Qlong (n t : ℕ) (s : State) : Prop :=
  ∀ v ∈ activeVertices n t, ∀ i j h₂ : ℕ,
    t ≤ i → t ≤ j → t ≤ h₂ → i < R₀ n → j < R₀ n → h₂ < R₀ n →
      |twoHorizonLongWeight (certifiedPlan cutoff0 eta0 n) (aStar0 n) t t h₂ s v i j -
        discreteLongPairWeight (certifiedPlan cutoff0 eta0 n) (aStar0 n) v i j| ≤
        (n : ℝ) ^ (-(eta0 / 18))

/-- The main coefficient of the short-line `(G3)` affine bound. Loose by design:
it only enters the `O(1)` part of `P1`, and `1 / psi(clock) ≤ exp UShort` by
`NibbleClockHorizonClosure.certifiedPlan_clock_le_U`. -/
noncomputable def g3ShortK : ℝ := 2 * Real.exp UShort

theorem g3ShortK_nonneg : 0 ≤ g3ShortK := by
  unfold g3ShortK
  exact mul_nonneg zero_le_two (Real.exp_nonneg _)

/-- The floor of the short-line `(G3)` affine bound. -/
noncomputable def g3ShortFloor (n : ℕ) : ℝ := 2 * Real.exp UShort * g3Floor n

theorem g3ShortFloor_nonneg (n : ℕ) : 0 ≤ g3ShortFloor n := by
  unfold g3ShortFloor
  exact mul_nonneg (mul_nonneg zero_le_two (Real.exp_nonneg _)) (g3Floor_nonneg n)

/-- The Gronwall constant in the two-sided short-line `(G3short)` error. -/
noncomputable def g3ShortGronwallConst : ℝ :=
  8 * ((shortDirections cutoff0).card : ℝ) *
    ((1 + UShort) * Real.exp UShort) ^ ((shortDirections cutoff0).card + 1) *
    (2 + UShort) * (2 * Real.exp UShort) *
    (1 + UShort) ^ (shortDirections cutoff0).card

/-- The Gronwall error coefficient `min 1 (n^(-0.15 η) * exp(C_gron * Λ_t))`
in the two-sided short-line `(G3short)` bound. -/
noncomputable def g3ShortErrCoeff (n t : ℕ) : ℝ :=
  min 1 ((n : ℝ) ^ (-(3 : ℝ) / 20 * eta0) *
    Real.exp (g3ShortGronwallConst *
      ∑ j ∈ Finset.range t, (certifiedPlan cutoff0 eta0 n).increment j))

theorem g3ShortErrCoeff_nonneg (n t : ℕ) : 0 ≤ g3ShortErrCoeff n t := by
  unfold g3ShortErrCoeff
  exact le_min zero_le_one (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (Real.exp_nonneg _))

theorem g3ShortErrCoeff_le_one (n t : ℕ) : g3ShortErrCoeff n t ≤ 1 := by
  unfold g3ShortErrCoeff
  exact min_le_left _ _

/-- (`G3short`) Manuscript (G3) on the short lines `1 ≤ a(L) ≤ A₀` in two-sided
concentration form, matching `NibbleG4CertifiedRoundDrift.certified_twoHorizon_relative_drift_le`
and implying the one-sided affine bound via `hittingWeight_le_of_G3short`.
Source: manuscript §4.2 (`:305-306`) with `ψ_eff(L, q) = ψ(L, q)` for `a(L) ≤ A₀`. -/
def G3short (n t : ℕ) (s : State) : Prop :=
  ∀ v ∈ RawNibbleTarget.grid n,
    ∀ d ∈ shortDirections cutoff0,
      (lineVertices (certifiedPlan cutoff0 eta0 n).grid v d ∩ s.raw).card ≤ 1 →
        let plan := certifiedPlan cutoff0 eta0 n
        |Bench.Tier1ODE.psi (clock (load plan v d t)) *
            hittingWeight (sc₀ n) t s (lineVertices plan.grid v d) -
          ((lineVertices (plan.grid ∩ plan.rectangle t) v d).card : ℝ) / plan.side| ≤
          g3ShortErrCoeff n t *
            max (((lineVertices (plan.grid ∩ plan.rectangle t) v d).card : ℝ) / plan.side)
              (g3Floor n)

theorem hittingWeight_le_of_G3short {n t : ℕ} {s : State} (hcut : cutoff0 ≤ n)
    (hG3short : G3short n t s) {v : Point} (hv : v ∈ RawNibbleTarget.grid n)
    {d : Point} (hd : d ∈ shortDirections cutoff0)
    (hcard : (lineVertices (certifiedPlan cutoff0 eta0 n).grid v d ∩ s.raw).card ≤ 1) :
    hittingWeight (sc₀ n) t s
        (lineVertices (certifiedPlan cutoff0 eta0 n).grid v d) ≤
      g3ShortK * ((lineVertices ((certifiedPlan cutoff0 eta0 n).grid ∩
          (certifiedPlan cutoff0 eta0 n).rectangle t) v d).card : ℝ) /
          (certifiedPlan cutoff0 eta0 n).side + g3ShortFloor n := by
  let plan := certifiedPlan cutoff0 eta0 n
  have hbound := hG3short v hv d hd hcard
  dsimp only at hbound
  have hle : Bench.Tier1ODE.psi (clock (load plan v d t)) *
      hittingWeight (sc₀ n) t s (lineVertices plan.grid v d) ≤
      ((lineVertices (plan.grid ∩ plan.rectangle t) v d).card : ℝ) / plan.side +
        g3ShortErrCoeff n t *
          max (((lineVertices (plan.grid ∩ plan.rectangle t) v d).card : ℝ) / plan.side)
            (g3Floor n) := by
    linarith only [(abs_le.mp hbound).2]
  have hc0 : 0 ≤ ((lineVertices (plan.grid ∩ plan.rectangle t) v d).card : ℝ) / plan.side :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hfl0 : 0 ≤ g3Floor n := g3Floor_nonneg n
  have hmax : max (((lineVertices (plan.grid ∩ plan.rectangle t) v d).card : ℝ) / plan.side)
      (g3Floor n) ≤
      ((lineVertices (plan.grid ∩ plan.rectangle t) v d).card : ℝ) / plan.side + g3Floor n :=
    max_le (le_add_of_nonneg_right hfl0) (le_add_of_nonneg_left hc0)
  have herr_le : g3ShortErrCoeff n t *
      max (((lineVertices (plan.grid ∩ plan.rectangle t) v d).card : ℝ) / plan.side)
        (g3Floor n) ≤
      ((lineVertices (plan.grid ∩ plan.rectangle t) v d).card : ℝ) / plan.side + g3Floor n :=
    (mul_le_of_le_one_left (le_max_of_le_right hfl0) (g3ShortErrCoeff_le_one n t)).trans hmax
  have hpsi_le : Bench.Tier1ODE.psi (clock (load plan v d t)) *
      hittingWeight (sc₀ n) t s (lineVertices plan.grid v d) ≤
      2 * (((lineVertices (plan.grid ∩ plan.rectangle t) v d).card : ℝ) / plan.side) +
        g3Floor n := by
    linarith only [hle, herr_le]
  obtain ⟨hsize, hprim, horient⟩ := NibbleMedDirectionBudget.mem_shortDirections_iff.mp hd
  have hU : clock (load plan v d t) ≤ UShort :=
    certifiedPlan_clock_le_U hcut v d hsize hprim horient
  have hclock0 : 0 ≤ clock (load plan v d t) := clock_nonneg _
  have hpsi_lo : Real.exp (-UShort) ≤ Bench.Tier1ODE.psi (clock (load plan v d t)) := by
    calc
      Real.exp (-UShort) ≤ Real.exp (-(clock (load plan v d t))) :=
        Real.exp_le_exp.mpr (neg_le_neg hU)
      _ ≤ Bench.Tier1ODE.psi (clock (load plan v d t)) := by
        unfold Bench.Tier1ODE.psi
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (show 1 ≤ 1 + clock (load plan v d t) from le_add_of_nonneg_right hclock0)
          (Real.exp_nonneg _)
  have hpsi_pos : 0 < Bench.Tier1ODE.psi (clock (load plan v d t)) := by
    unfold Bench.Tier1ODE.psi
    exact mul_pos (by linarith only [hclock0]) (Real.exp_pos _)
  have hinv_le : (Bench.Tier1ODE.psi (clock (load plan v d t)))⁻¹ ≤ Real.exp UShort := by
    rw [inv_le_comm₀ hpsi_pos (Real.exp_pos UShort)]
    simpa only [Real.exp_neg] using hpsi_lo
  have hstep1 : hittingWeight (sc₀ n) t s (lineVertices plan.grid v d) ≤
      (Bench.Tier1ODE.psi (clock (load plan v d t)))⁻¹ *
        (2 * (((lineVertices (plan.grid ∩ plan.rectangle t) v d).card : ℝ) / plan.side) +
          g3Floor n) := by
    calc
      hittingWeight (sc₀ n) t s (lineVertices plan.grid v d)
        = (Bench.Tier1ODE.psi (clock (load plan v d t)))⁻¹ *
            (Bench.Tier1ODE.psi (clock (load plan v d t)) *
              hittingWeight (sc₀ n) t s (lineVertices plan.grid v d)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hpsi_pos.ne', one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hpsi_le (inv_nonneg.mpr hpsi_pos.le)
  have hstep2 : (Bench.Tier1ODE.psi (clock (load plan v d t)))⁻¹ *
      (2 * (((lineVertices (plan.grid ∩ plan.rectangle t) v d).card : ℝ) / plan.side) +
        g3Floor n) ≤
      Real.exp UShort *
        (2 * (((lineVertices (plan.grid ∩ plan.rectangle t) v d).card : ℝ) / plan.side) +
          g3Floor n) :=
    mul_le_mul_of_nonneg_right hinv_le (add_nonneg (mul_nonneg zero_le_two hc0) hfl0)
  have hstep3 : Real.exp UShort *
      (2 * (((lineVertices (plan.grid ∩ plan.rectangle t) v d).card : ℝ) / plan.side) +
        g3Floor n) ≤
      g3ShortK * ((lineVertices (plan.grid ∩ plan.rectangle t) v d).card : ℝ) / plan.side +
        g3ShortFloor n := by
    unfold g3ShortK g3ShortFloor
    have hexp_fl : 0 ≤ Real.exp UShort * g3Floor n := mul_nonneg (Real.exp_nonneg _) hfl0
    rw [mul_add, ← mul_assoc, mul_comm (Real.exp UShort) 2, mul_div_assoc]
    linarith only [hexp_fl]
  exact hstep1.trans (hstep2.trans hstep3)

/-- (`Cq`) Manuscript (G1) (`:299`): the cumulative unweighted hit count
`C_q(w, L) = |H(w, L) ∩ W_{≤ q}|` on the coded line traces. -/
def Cq (n t : ℕ) (s : State) : Prop :=
  ∀ j ∈ codedChecks (sc₀ n).grid (sc₀ n).grid,
    ((hittingVertices (sc₀ n).grid j.1 (codedTrace (sc₀ n).grid j.2.1 j.2.2) ∩ s.raw).card : ℝ) ≤
      (n : ℝ) ^ (eta0 / 10)

/-- (P0) The §4.6 active compensated count. This is the payload of `hCounts`. -/
def P0 (n t : ℕ) (s : State) : Prop :=
  activeCompensatedCount n t s (errOf n)

/-- (P1) The §4.6 conflict weights. This is the payload of `hWeights`. The bounds
are explicit rather than existential so that the failure mass is estimable. -/
def P1 (n t : ℕ) (s : State) : Prop :=
  (∀ w ∈ candidates (sc₀ n) t s, candidateActiveWeight (sc₀ n) t s w ≤ dBound n) ∧
  (∀ w ∈ candidates (sc₀ n) t s, candidateCodegreeWeight (sc₀ n) t s w ≤ qBound n)

/-- Index type of the joint good event. Using a `Finset`-indexed `∀` rather than a
chain of `∧` makes `P n` match `eventually_sum_failureMass_le` directly. -/
inductive Comp
  | g1a | g1b | dmed | g2 | g2line | g3 | g3short | g4 | yov
  | dlong | qlong | cq | p0 | p1
  deriving DecidableEq

def compSet : Finset Comp :=
  {Comp.g1a, Comp.g1b, Comp.dmed, Comp.g2, Comp.g2line, Comp.g3, Comp.g3short, Comp.g4,
   Comp.yov, Comp.dlong, Comp.qlong, Comp.cq, Comp.p0, Comp.p1}

def compPred (n : ℕ) (i : Comp) (t : ℕ) (s : State) : Prop :=
  match i with
  | Comp.g1a => G1a n t s
  | Comp.g1b => G1b n t s
  | Comp.dmed => Dmed n t s
  | Comp.g2 => G2 n t s
  | Comp.g2line => G2line n t s
  | Comp.g3 => G3 n t s
  | Comp.g4 => G4 n t s
  | Comp.g3short => G3short n t s
  | Comp.yov => Yov n t s
  | Comp.dlong => Dlong n t s
  | Comp.qlong => Qlong n t s
  | Comp.cq => Cq n t s
  | Comp.p0 => P0 n t s
  | Comp.p1 => P1 n t s

/-- The joint good event `(G1)–(G4)` together with `Dmed`, `G2line`, `Yov`,
`G3short`, `Dlong`, `Qlong`, `Cq` and the two §4.6 payloads. -/
def P (n t : ℕ) (s : State) : Prop :=
  ∀ i ∈ compSet, compPred n i t s

theorem P_g1a {n t : ℕ} {s : State} (h : P n t s) : G1a n t s :=
  h Comp.g1a (by simp [compSet])

theorem P_g1b {n t : ℕ} {s : State} (h : P n t s) : G1b n t s :=
  h Comp.g1b (by simp [compSet])

theorem P_dmed {n t : ℕ} {s : State} (h : P n t s) : Dmed n t s :=
  h Comp.dmed (by simp [compSet])

theorem P_g2 {n t : ℕ} {s : State} (h : P n t s) : G2 n t s :=
  h Comp.g2 (by simp [compSet])

theorem P_g2line {n t : ℕ} {s : State} (h : P n t s) : G2line n t s :=
  h Comp.g2line (by simp [compSet])

theorem P_g3 {n t : ℕ} {s : State} (h : P n t s) : G3 n t s :=
  h Comp.g3 (by simp [compSet])

theorem P_g3short {n t : ℕ} {s : State} (h : P n t s) : G3short n t s :=
  h Comp.g3short (by simp [compSet])

theorem P_yov {n t : ℕ} {s : State} (h : P n t s) : Yov n t s :=
  h Comp.yov (by simp [compSet])

theorem P_dlong {n t : ℕ} {s : State} (h : P n t s) : Dlong n t s :=
  h Comp.dlong (by simp [compSet])

theorem P_qlong {n t : ℕ} {s : State} (h : P n t s) : Qlong n t s :=
  h Comp.qlong (by simp [compSet])

theorem P_cq {n t : ℕ} {s : State} (h : P n t s) : Cq n t s :=
  h Comp.cq (by simp [compSet])

/-- On any `goodBefore (sc₀ n) (P n) q q s` history (equivalently
`GoodPrefix (sc₀ n) (P n) (q - 1) s`, never accessing `P n q s` or `G3 n q s`),
the real medium-direction line survival product `medLineGamma` at step `q` stays
at least `psiEffLower = 1 - η²/10⁴` for all sufficiently large `n`. -/
theorem medLineGamma_lower_of_goodBefore :
    ∀ᶠ n in atTop, ∀ q s, goodBefore (sc₀ n) (P n) q q s →
      ∀ v ∈ RawNibbleTarget.grid n,
        ∀ d ∈ (shortDirections (aStar0 n)).filter (fun d => cutoff0 < directionSize d),
          psiEffLower ≤
            medLineGamma (sc₀ n) (lineVertices (certifiedPlan cutoff0 eta0 n).grid v d)
              (decode s) q := by
  filter_upwards [eventually_medLineGamma_lower] with n hgamma
  intro q s hgood v hv d hd
  have hpref : GoodPrefix (sc₀ n) (P n) (q - 1) s :=
    (goodBefore_target (sc₀ n) (P n) q s).mp hgood
  have hlow : 1 - eta0 ^ 2 / 10 ^ 4 ≤
      medLineGamma (sc₀ n) (lineVertices (certifiedPlan cutoff0 eta0 n).grid v d)
        (decode s) q := by
    refine hgamma q (decode s) v d hd ?_
    intro r hr0 hrq hcard
    cases r with
    | zero => exact absurd hr0 (Nat.lt_irrefl 0)
    | succ k =>
      have hk_lt : k < q - 1 := by omega
      have hGk := P_g3 (hpref k hk_lt)
      exact hGk v hv d hd hcard
  exact hlow

/-- Corollary of `medLineGamma_lower_of_goodBefore` when the caller already has
the stronger `GoodPrefix (sc₀ n) (P n) q s`. -/
theorem medLineGamma_lower_of_goodPrefix :
    ∀ᶠ n in atTop, ∀ t s, GoodPrefix (sc₀ n) (P n) t s →
      ∀ v ∈ RawNibbleTarget.grid n,
        ∀ d ∈ (shortDirections (aStar0 n)).filter (fun d => cutoff0 < directionSize d),
          psiEffLower ≤
            medLineGamma (sc₀ n) (lineVertices (certifiedPlan cutoff0 eta0 n).grid v d)
              (decode s) t := by
  filter_upwards [medLineGamma_lower_of_goodBefore] with n hgb
  intro t s hgood v hv d hd
  refine hgb t s ((goodBefore_target (sc₀ n) (P n) t s).mpr ?_) v hv d hd
  exact fun r hr => hgood r (lt_of_lt_of_le hr (Nat.sub_le t 1))

/-- **Conditional G3 bridge on first-failure histories.**
For all sufficiently large `n`, any target round `q`, and any reachable state `s`
satisfying `goodBefore (sc₀ n) (P n) q q s` (equivalently `GoodPrefix (sc₀ n) (P n) (q - 1) s`,
so neither `P n q s` nor `G3 n q s` is assumed), the manuscript's Proposition 4.5 /
line 306 two-sided deviation condition (`manuscriptG3Deviation`) with true survival
denominator `medLineGamma` implies the formal affine `G3 n q s`. -/
theorem eventually_g3_of_manuscript_deviation :
    ∀ᶠ n in atTop, ∀ q s,
      Reachable (sc₀ n) q 0 initial s →
      goodBefore (sc₀ n) (P n) q q s →
      manuscriptG3Deviation n q s →
      G3 n q s := by
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    eventually_errOf_le_eta0_div_200,
    medLineGamma_lower_of_goodBefore] with n hn herr hgamma
  intro q s hs hgood hdev v hv d hd hcard
  let m : ℝ :=
    ((lineVertices ((certifiedPlan cutoff0 eta0 n).grid ∩
        (certifiedPlan cutoff0 eta0 n).rectangle q) v d).card : ℝ) /
      (certifiedPlan cutoff0 eta0 n).side
  have hm : 0 ≤ m := by positivity
  have hψ : psiEffLower ≤
      medLineGamma (sc₀ n) (lineVertices (certifiedPlan cutoff0 eta0 n).grid v d)
        (decode s) q :=
    hgamma q s hgood v hv d hd
  have hbridge := g3_affine_of_manuscript hn hm (errOf_nonneg n) herr hψ
    (hdev v hv d hd hcard)
  change hittingWeight (sc₀ n) q s
      (lineVertices (certifiedPlan cutoff0 eta0 n).grid v d) ≤
    g3K * ((lineVertices ((certifiedPlan cutoff0 eta0 n).grid ∩
        (certifiedPlan cutoff0 eta0 n).rectangle q) v d).card : ℝ) /
        (certifiedPlan cutoff0 eta0 n).side + g3Floor n
  dsimp only [m] at hbridge
  rw [← mul_div_assoc] at hbridge
  exact hbridge

theorem P_g4 {n t : ℕ} {s : State} (h : P n t s) : G4 n t s :=
  h Comp.g4 (by simp [compSet])

theorem P_p0 {n t : ℕ} {s : State} (h : P n t s) : P0 n t s :=
  h Comp.p0 (by simp [compSet])

theorem P_p1 {n t : ℕ} {s : State} (h : P n t s) : P1 n t s :=
  h Comp.p1 (by simp [compSet])
/-! ### `hCounts`: direct read of the `P0` component -/

/-- `P0` gives the compensator lower bound on every candidate, which is the
`hPredicate` input of `eventually_first_compensator_failure_le_exposures`. -/
theorem compensator_lower_of_P {n t : ℕ} {s : State} (h : P n t s) :
    ∀ w ∈ candidates (sc₀ n) t s,
      (n : ℝ) ^ (-((249 : ℝ) / 250) - eta0 / 10) ≤ compensator (sc₀ n) t s w :=
  (P_p0 h).2.2

theorem hCounts_of_P :
    ∀ᶠ n in atTop, 0 ≤ errOf n ∧ ∀ t < R₀ n, ∀ s,
      (∃ bits, s = run (sc₀ n) bits t) → GoodPrefix (sc₀ n) (P n) t s →
      activeCompensatedCount n t s (errOf n) := by
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  refine ⟨errOf_nonneg n, fun t ht s hr hg => ?_⟩
  exact activeCount_of_good_prefix n hn (P n) (errOf_nonneg n)
    (fun t' _ s' _ hP => P_p0 hP) t ht s hr hg

/-! ### `hWeights`: direct read of the `P1` component -/

/-- At round 0 the raw set is empty, so no line through `w` carries a witness and
the active weight vanishes. -/
private theorem witnesses_initial_empty (v w : Point) : witnesses initial v w = ∅ := by
  ext z
  simp [witnesses, initial]

private theorem candidateActiveWeight_initial (sc : Schedule) (w : Point) :
    candidateActiveWeight sc 0 initial w = 0 := by
  unfold candidateActiveWeight
  have hempty : (candidates sc 0 initial).filter
      (fun z => z ≠ w ∧ (witnesses initial w z).card = 1) = ∅ := by
    ext z
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro _ hz
    have : (witnesses initial w z).card = 0 := by
      rw [witnesses_initial_empty]; simp
    omega
  rw [hempty, Finset.sum_empty]

/-- Round-0 compensators are all `1`. -/
private theorem compensator_initial (sc : Schedule) (v : Point) :
    compensator sc 0 initial v = sc.shortSurvival 0 v * 1 := rfl

/-- At round 0 the codegree weight of an ordered pair is `1 / n²`, because the
compensators are `1` on the certified schedule. -/
private theorem codegreeWeight_initial_term (sc : Schedule) (z1 z2 : Point)
    (h1 : compensator sc 0 initial z1 = 1) (h2 : compensator sc 0 initial z2 = 1) :
    (1 / ((sc.side : ℝ) * compensator sc 0 initial z1)) *
      (1 / ((sc.side : ℝ) * compensator sc 0 initial z2)) =
      (1 / (sc.side : ℝ)) * (1 / (sc.side : ℝ)) := by
  rw [h1, h2]
  simp

/-- **The round-0 codegree bound.** Discharged by
`NibbleRound0Codegree.codegreeWeight_initial_le`; the shell estimate sketched in the
docstring of that module is fully proved there, so this is a theorem rather than an
assumption. -/
def Round0CodegreeBound (n : ℕ) : Prop :=
  ∀ w ∈ candidates (sc₀ n) 0 initial,
    candidateCodegreeWeight (sc₀ n) 0 initial w ≤ qBound n

theorem round0CodegreeBound_of_ge_one {n : ℕ} (hn : 1 ≤ n) : Round0CodegreeBound n := by
  intro w hw
  have h := NibbleRound0Codegree.codegreeWeight_initial_le n hn w hw
  have hCQ : (4 : ℝ) ≤ CQ := by
    unfold CQ
    have hk : 0 ≤ g3K ^ 2 := sq_nonneg g3K
    linarith
  have hlog : 0 ≤ 1 + Real.log (n : ℝ) := by
    have h : 0 ≤ Real.log (n : ℝ) := by
      rcases eq_or_ne n 0 with rfl | hne
      · simp
      · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne)
    linarith
  have hle : 4 * (1 + Real.log (n : ℝ)) ≤ CQ * (1 + Real.log (n : ℝ)) :=
    mul_le_mul_of_nonneg_right hCQ hlog
  unfold qBound
  exact h.trans hle
theorem eventually_round0CodegreeBound : ∀ᶠ n in atTop, Round0CodegreeBound n :=
  eventually_ge_atTop (1 : ℕ) |>.mono fun _ hn => round0CodegreeBound_of_ge_one hn

/-- `GoodPrefix` at round `t + 1` supplies `P n (t + 1)` on the replayed state,
and `Reachable` identifies that state with `s`. -/
private theorem P_of_goodPrefix_succ {n t : ℕ} {s : State}
    (hr : Reachable (sc₀ n) (t + 1) 0 initial s) (hg : GoodPrefix (sc₀ n) (P n) (t + 1) s) :
    P n (t + 1) s := by
  have h1 := hg t (Nat.lt_succ_self t)
  rwa [reachable_replay (sc₀ n) (t + 1) s hr] at h1

/-- `Reachable` at round 0 pins the state to `initial`. -/
private theorem eq_initial_of_reachable_zero {sc : Schedule} {s : State}
    (hr : Reachable sc 0 0 initial s) : s = initial := hr

theorem hWeights_of_P :
    ∀ᶠ n in atTop, ∀ t < R₀ n, ∀ s,
      Reachable (sc₀ n) t 0 initial s → GoodPrefix (sc₀ n) (P n) t s →
      ∃ D Q : ℝ, 0 ≤ D ∧ 0 ≤ Q ∧ D + Q ≤ Cw * Real.log (n : ℝ) ∧
        (∀ w ∈ candidates (sc₀ n) t s, candidateActiveWeight (sc₀ n) t s w ≤ D) ∧
        (∀ w ∈ candidates (sc₀ n) t s, candidateCodegreeWeight (sc₀ n) t s w ≤ Q) := by
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn3 t ht s hr hg
  have hn1 : 1 ≤ n := by omega
  cases t with
  | zero =>
    have hs : s = initial := eq_initial_of_reachable_zero hr
    refine ⟨dBound n, qBound n, dBound_nonneg hn1, qBound_nonneg n,
      dBound_add_qBound hn3, ?_, ?_⟩
    · intro w _
      rw [hs, candidateActiveWeight_initial]
      exact dBound_nonneg hn1
    · intro w hw
      rw [hs] at hw ⊢
      exact round0CodegreeBound_of_ge_one hn1 w hw
  | succ t' =>
    obtain ⟨hact, hcod⟩ := P_p1 (P_of_goodPrefix_succ hr hg)
    exact ⟨dBound n, qBound n, dBound_nonneg hn1, qBound_nonneg n,
      dBound_add_qBound hn3, hact, hcod⟩

section G1bFirstFailure

private theorem entry_23_95 : StaticDensityCertificate.entry 23 95 = 2918 := by
  have h := StaticDensityCertificate.max_entry_witness
  unfold StaticDensityCertificate.entry
  cases hrow : StaticDensityCertificate.matrix[23]? with
  | none => simp [hrow] at h
  | some row =>
    simp only [hrow, Option.bind_some, Option.getD_some] at h ⊢
    simp [h]

private theorem mem_le_sum_of_nonneg {x : ℝ} {xs : List ℝ}
    (hx : x ∈ xs) (hnn : ∀ y ∈ xs, 0 ≤ y) : x ≤ xs.sum := by
  induction xs with
  | nil => simp at hx
  | cons a t ih =>
    rcases List.mem_cons.mp hx with rfl | ht
    · have ht0 : 0 ≤ t.sum := List.sum_nonneg fun y hy => hnn y (List.mem_cons_of_mem _ hy)
      rw [List.sum_cons]
      linarith
    · have ha0 : 0 ≤ a := hnn a List.mem_cons_self
      have iht := ih ht (fun y hy => hnn y (List.mem_cons_of_mem _ hy))
      rw [List.sum_cons]
      linarith

/-- `densityBound0 ≤ B0`, witnessed by cell `(23, 95)` of the static 96×96
density table (avoiding unfolding `certifiedPlan` or `fullLeaves`). -/
theorem densityBound0_le_B0 : densityBound0 ≤ B0 := by
  have hpart := CertificateScheduleSetup.actual_piece_partition
    (x := (23 : ℝ) / 96) (y := (95 : ℝ) / 96)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨p, ⟨hp, hreg⟩, _⟩ := hpart
  have hcolrow : (p.col : ℝ) / 96 ≤ (23 : ℝ) / 96 ∧
      (23 : ℝ) / 96 < ((p.col : ℝ) + 1) / 96 ∧
      (p.row : ℝ) / 96 ≤ (95 : ℝ) / 96 ∧
      (95 : ℝ) / 96 < ((p.row : ℝ) + 1) / 96 := by
    simp only [NibbleRectanglePlan.region, rectangle, clippedLeft, clippedRight,
      Set.mem_prod, Set.mem_Ico, Rat.cast_max, Rat.cast_min, Rat.cast_div, Rat.cast_natCast,
      Rat.cast_add, Rat.cast_one, Rat.cast_ofNat, max_le_iff, lt_min_iff] at hreg
    exact ⟨hreg.1.1.2, hreg.1.2.2, hreg.2.1.2, hreg.2.2.2⟩
  have hcol : p.col = 23 := by
    have h1 : (p.col : ℝ) ≤ 23 := by linarith [hcolrow.1]
    have h2 : (23 : ℝ) < (p.col : ℝ) + 1 := by linarith [hcolrow.2.1]
    have h1N : p.col ≤ 23 := by exact_mod_cast h1
    have h2N : 23 < p.col + 1 := by exact_mod_cast h2
    omega
  have hrow : p.row = 95 := by
    have h1 : (p.row : ℝ) ≤ 95 := by linarith [hcolrow.2.2.1]
    have h2 : (95 : ℝ) < (p.row : ℝ) + 1 := by linarith [hcolrow.2.2.2]
    have h1N : p.row ≤ 95 := by exact_mod_cast h1
    have h2N : 95 < p.row + 1 := by exact_mod_cast h2
    omega
  have hdens : (rectangle p).density = densityBound0 := by
    unfold rectangle
    dsimp only
    rw [hcol, hrow, entry_23_95]
    norm_num [StaticDensityCertificate.density, densityBound0]
  have hmem_st : rectangle p ∈ certifiedStages := by
    unfold certifiedStages stages
    exact List.mem_map_of_mem hp
  have hmem_dens : densityBound0 ∈ certifiedStages.map NibbleRectanglePlan.RectangleStage.density := by
    rw [← hdens]
    exact List.mem_map_of_mem hmem_st
  refine mem_le_sum_of_nonneg hmem_dens fun y hy => ?_
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
  exact certifiedStages_density_nonneg r hr

attribute [local irreducible] certifiedPlan certifiedStages

private theorem schedule_plan_grid (plan : Plan) : (schedule plan).grid = plan.grid := rfl
private theorem schedule_plan_side (plan : Plan) : (schedule plan).side = plan.side := rfl
private theorem schedule_plan_rectangle (plan : Plan) (t : ℕ) :
    (schedule plan).rectangle t = plan.rectangle t := rfl

private theorem hittingWeight_initial_le_g3_aux (plan : Plan) (v d : Point)
    {floor : ℝ} (hf : 0 ≤ floor) :
    hittingWeight (schedule plan) 0 initial (lineVertices plan.grid v d) ≤
      g3K * ((lineVertices (plan.grid ∩ plan.rectangle 0) v d).card : ℝ) / plan.side +
        floor := by
  have hcomp : ∀ w, compensator (schedule plan) 0 initial w = 1 :=
    NibbleClockWeights.schedule_compensator_initial plan
  have hsub : eligible (schedule plan) 0 initial (lineVertices plan.grid v d) ⊆
      lineVertices (plan.grid ∩ plan.rectangle 0) v d := by
    intro w hw
    obtain ⟨hwC, hwL⟩ := Finset.mem_inter.mp hw
    obtain ⟨hwG, hwR, _⟩ := (mem_candidates_iff (schedule plan) 0 initial w).mp hwC
    rw [schedule_plan_grid] at hwG
    rw [schedule_plan_rectangle] at hwR
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_inter.mpr ⟨hwG, hwR⟩, (Finset.mem_filter.mp hwL).2⟩
  have hhw : hittingWeight (schedule plan) 0 initial (lineVertices plan.grid v d) =
      ((eligible (schedule plan) 0 initial (lineVertices plan.grid v d)).card : ℝ) /
        (plan.side : ℝ) := by
    unfold hittingWeight
    rw [schedule_plan_side]
    calc
      ∑ w ∈ eligible (schedule plan) 0 initial (lineVertices plan.grid v d),
          1 / ((plan.side : ℝ) * compensator (schedule plan) 0 initial w)
        = ∑ _w ∈ eligible (schedule plan) 0 initial (lineVertices plan.grid v d),
            (1 / (plan.side : ℝ)) := by
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [hcomp w, mul_one]
      _ = ((eligible (schedule plan) 0 initial (lineVertices plan.grid v d)).card : ℝ) /
            (plan.side : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  have hcard : ((eligible (schedule plan) 0 initial (lineVertices plan.grid v d)).card : ℝ) /
      (plan.side : ℝ) ≤
      ((lineVertices (plan.grid ∩ plan.rectangle 0) v d).card : ℝ) / (plan.side : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub)
      (Nat.cast_nonneg _)
  have hk1 : 1 ≤ g3K := by norm_num [g3K, eta0]
  have hm_nn : 0 ≤ ((lineVertices (plan.grid ∩ plan.rectangle 0) v d).card : ℝ) /
      (plan.side : ℝ) := by positivity
  calc
    hittingWeight (schedule plan) 0 initial (lineVertices plan.grid v d)
      ≤ ((lineVertices (plan.grid ∩ plan.rectangle 0) v d).card : ℝ) / (plan.side : ℝ) := by
        rw [hhw]; exact hcard
    _ ≤ g3K * (((lineVertices (plan.grid ∩ plan.rectangle 0) v d).card : ℝ) /
          (plan.side : ℝ)) := le_mul_of_one_le_left hm_nn hk1
    _ ≤ g3K * ((lineVertices (plan.grid ∩ plan.rectangle 0) v d).card : ℝ) / (plan.side : ℝ) +
          floor := by
        rw [← mul_div_assoc]
        exact le_add_of_nonneg_right hf

/-- At round `0` (`initial`), every compensator is `1` and every candidate lies in
`plan.grid ∩ plan.rectangle 0`, giving the initial `G3` upper bound. -/
theorem hittingWeight_initial_le_g3 (n : ℕ) (v d : Point) :
    let plan := certifiedPlan cutoff0 eta0 n
    hittingWeight (schedule plan) 0 initial (lineVertices plan.grid v d) ≤
      g3K * ((lineVertices (plan.grid ∩ plan.rectangle 0) v d).card : ℝ) / plan.side +
        g3Floor n :=
  hittingWeight_initial_le_g3_aux (certifiedPlan cutoff0 eta0 n) v d (g3Floor_nonneg n)

/-- Exponent slack for `G1b`: keeping `30 * B0` in `medCap`, `A ≤ (21/20) x`,
`g3K ≤ 101/100`, `exp 1 - 1 ≤ 2`, and `densityBound0 ≤ B0`, the positive term
has coefficient `25.788 < 26`, leaving `≤ -4 * B0 * x ≤ -n^(eta0/10)`. -/
theorem g1b_exponent_le :
    ∀ᶠ n in atTop, ∀ q : ℕ,
      let plan := certifiedPlan cutoff0 eta0 n;
      let D := (shortDirections (aStar0 n)).filter (fun d => cutoff0 < directionSize d);
      -(medCap n) + (Real.exp 1 - 1) *
        (g3K * (8 * densityBound0 * (aStar0 n : ℝ)) +
          (D.card : ℝ) * (∑ r ∈ Finset.range q, plan.increment r * g3Floor n)) ≤
        -((n : ℝ) ^ (eta0 / 10)) := by
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (eta0 / 4)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num [eta0])).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1 : ℕ), tendsto_atTop.mp hlim (20 : ℝ)] with n hn hx20
  intro q plan D
  let x : ℝ := (n : ℝ) ^ (eta0 / 4)
  have hx_pos : 0 < x := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hA_le : (aStar0 n : ℝ) ≤ (21 / 20 : ℝ) * x := by
    have hceil : (aStar0 n : ℝ) < x + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hD_card : (D.card : ℝ) ≤ 4 * (aStar0 n : ℝ) ^ 2 :=
    NibbleCertifiedMedHitTail.medium_window_card_le (aStar0 n) cutoff0
  have hD_le : (D.card : ℝ) ≤ 4 * ((21 / 20 : ℝ) * x) ^ 2 := by
    refine hD_card.trans ?_
    have hA_nn : 0 ≤ (aStar0 n : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hsum_inc : (∑ r ∈ Finset.range q, plan.increment r) ≤ B0 := by
    have heq : (∑ r ∈ Finset.range q, plan.increment r) =
        ∑ r ∈ Finset.range q, (sc₀ n).increment r := by
      refine Finset.sum_congr rfl fun r _ => certifiedPlan_increment_eq n r
    rw [heq]
    exact certifiedSchedule_prefix_increment_le_B0 n q hn
  have hfloor_eq : g3Floor n = x⁻¹ := by
    unfold g3Floor
    dsimp only [x]
    exact Real.rpow_neg (Nat.cast_nonneg n) (eta0 / 4)
  have hfloor_sum :
      (∑ r ∈ Finset.range q, plan.increment r * g3Floor n) ≤ B0 * x⁻¹ := by
    rw [← Finset.sum_mul, hfloor_eq]
    exact mul_le_mul_of_nonneg_right hsum_inc (inv_nonneg.mpr hx_pos.le)
  have hk_le : g3K ≤ 101 / 100 := by norm_num [g3K, eta0]
  have hd_le : densityBound0 ≤ B0 := densityBound0_le_B0
  have hd_nn : 0 ≤ densityBound0 := by norm_num [densityBound0]
  have hB0 : 0 ≤ B0 := B0_nonneg
  have hterm1 : g3K * (8 * densityBound0 * (aStar0 n : ℝ)) ≤
      (101 / 100 : ℝ) * (8 * B0 * ((21 / 20 : ℝ) * x)) := by
    have h8 : 8 * densityBound0 * (aStar0 n : ℝ) ≤ 8 * B0 * ((21 / 20 : ℝ) * x) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hd_le (by norm_num))
        hA_le (Nat.cast_nonneg _) (by positivity)
    exact mul_le_mul hk_le h8 (by positivity) (by positivity)
  have hterm2 :
      (D.card : ℝ) * (∑ r ∈ Finset.range q, plan.increment r * g3Floor n) ≤
        (4 * ((21 / 20 : ℝ) * x) ^ 2) * (B0 * x⁻¹) := by
    have hsum_nn : 0 ≤ ∑ r ∈ Finset.range q, plan.increment r * g3Floor n :=
      Finset.sum_nonneg fun r _ =>
        mul_nonneg (certifiedPlan_increment_nonneg n r) (g3Floor_nonneg n)
    exact mul_le_mul hD_le hfloor_sum hsum_nn (by positivity)
  have hterm2_eq : (4 * ((21 / 20 : ℝ) * x) ^ 2) * (B0 * x⁻¹) =
      (4 * (21 / 20 : ℝ) ^ 2) * (B0 * x) := by
    have hx_ne : x ≠ 0 := hx_pos.ne'
    field_simp [hx_ne]
  have hsum_pos :
      g3K * (8 * densityBound0 * (aStar0 n : ℝ)) +
          (D.card : ℝ) * ∑ r ∈ Finset.range q, plan.increment r * g3Floor n ≤
        (8 * (101 / 100 : ℝ) * (21 / 20 : ℝ) + 4 * (21 / 20 : ℝ) ^ 2) * (B0 * x) := by
    have h1 : (101 / 100 : ℝ) * (8 * B0 * ((21 / 20 : ℝ) * x)) =
        (8 * (101 / 100 : ℝ) * (21 / 20 : ℝ)) * (B0 * x) := by ring
    linarith [hterm1, hterm2, hterm2_eq, h1]
  have hexp1 : Real.exp 1 - 1 ≤ 2 := by linarith [Real.exp_one_lt_d9]
  have hexp1_nn : 0 ≤ Real.exp 1 - 1 := sub_nonneg.mpr (Real.one_le_exp zero_le_one)
  have hinner_nn : 0 ≤
      g3K * (8 * densityBound0 * (aStar0 n : ℝ)) +
        (D.card : ℝ) * ∑ r ∈ Finset.range q, plan.increment r * g3Floor n := by
    refine add_nonneg (mul_nonneg g3K_nonneg (by positivity))
      (mul_nonneg (Nat.cast_nonneg _)
        (Finset.sum_nonneg fun r _ =>
          mul_nonneg (certifiedPlan_increment_nonneg n r) (g3Floor_nonneg n)))
  have hprod :
      (Real.exp 1 - 1) *
          (g3K * (8 * densityBound0 * (aStar0 n : ℝ)) +
            (D.card : ℝ) * ∑ r ∈ Finset.range q, plan.increment r * g3Floor n) ≤
        26 * (B0 * x) := by
    have hm := mul_le_mul hexp1 hsum_pos hinner_nn (by norm_num)
    have hnum : (2 : ℝ) * (8 * (101 / 100 : ℝ) * (21 / 20 : ℝ) + 4 * (21 / 20 : ℝ) ^ 2) ≤ 26 := by
      norm_num
    have hBx : 0 ≤ B0 * x := mul_nonneg B0_nonneg hx_pos.le
    calc
      _ ≤ 2 * ((8 * (101 / 100 : ℝ) * (21 / 20 : ℝ) + 4 * (21 / 20 : ℝ) ^ 2) * (B0 * x)) := hm
      _ = (2 * (8 * (101 / 100 : ℝ) * (21 / 20 : ℝ) + 4 * (21 / 20 : ℝ) ^ 2)) * (B0 * x) := by
          ring
      _ ≤ 26 * (B0 * x) := mul_le_mul_of_nonneg_right hnum hBx
  have hneg4 :
      -medCap n + (Real.exp 1 - 1) *
          (g3K * (8 * densityBound0 * (aStar0 n : ℝ)) +
            (D.card : ℝ) * ∑ r ∈ Finset.range q, plan.increment r * g3Floor n) ≤
        -4 * B0 * x := by
    have hmed : medCap n = 30 * B0 * x := rfl
    linarith
  have h1leB4 : 1 ≤ 4 * B0 := by
    have h4d : (1 : ℝ) ≤ 4 * densityBound0 := by norm_num [densityBound0]
    linarith [hd_le]
  have hrpow_cmp : (n : ℝ) ^ (eta0 / 10) ≤ x :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num [eta0])
  have h4Bx : (n : ℝ) ^ (eta0 / 10) ≤ 4 * B0 * x :=
    hrpow_cmp.trans (le_mul_of_one_le_left hx_pos.le h1leB4)
  linarith

private theorem goodBefore_mono_of_eq {sc sc' : Schedule} (heq : sc' = sc)
    (P : ℕ → State → Prop) (target r : ℕ) (s : State) (bits : sc'.grid → Bool)
    (h : goodBefore sc P target (r + 1) (transition sc' r s bits)) :
    goodBefore sc P target r s := by
  subst heq
  exact goodBefore_mono sc' P target r s bits h

/-- Single-vertex first-failure tail bound for `G1b` at step `t` (`q = t + 1`). -/
theorem g1b_vertex_stopped_tail_le :
    ∀ᶠ n in atTop, ∀ t : ℕ, ∀ v ∈ RawNibbleTarget.grid n,
      let plan := certifiedPlan cutoff0 eta0 n
      let D := (shortDirections (aStar0 n)).filter (fun d => cutoff0 < directionSize d)
      expectationFrom (sc₀ n) (fun s =>
        if goodBefore (sc₀ n) (P n) (t + 1) (t + 1) s ∧
            medCap n ≤ ((D.filter fun d => (lineSupport plan.grid v d ∩ s.raw).Nonempty).card : ℝ)
        then (1 : ℝ) else 0) (t + 1) 0 initial ≤
        Real.exp (-((n : ℝ) ^ (eta0 / 10))) := by
  filter_upwards [eventually_ge_atTop (1 : ℕ), g1b_exponent_le] with n hn hexp
  intro t v hvG plan D
  have hsc : schedule plan = sc₀ n := schedule_certifiedPlan_eq n
  nth_rw 1 [← hsc]
  have htail := NibbleCertifiedMedHitTail.medium_hit_count_tail_le n (t + 1) hn v
    (fun r s => goodBefore (sc₀ n) (P n) (t + 1) r s)
    (fun _ => g3K) (fun _ => g3Floor n) g3K (medCap n)
    g3K_nonneg (fun _ => g3K_nonneg) (fun _ _ => le_rfl) (fun _ => g3Floor_nonneg n)
    (fun r => certifiedPlan_increment_nonneg n r)
    (fun r s bits hact => goodBefore_mono_of_eq hsc (P n) (t + 1) r s bits hact)
    (fun r hr s hreach hact => by
      dsimp only
      intro d hd hcard
      cases r with
      | zero =>
        have hs0 : s = initial := eq_initial_of_reachable_zero hreach
        rw [hs0]
        exact hittingWeight_initial_le_g3 n v d
      | succ r' =>
        have hreach' : Reachable (sc₀ n) (r' + 1) 0 initial s := by
          rw [← hsc]; exact hreach
        have hgood_lt : GoodPrefix (sc₀ n) (P n) (r' + 1) s :=
          (goodBefore_of_lt (sc₀ n) (P n) hr s).mp hact
        have hP : P n (r' + 1) s := by
          have hp := hgood_lt r' (Nat.lt_succ_self r')
          rwa [reachable_replay (sc₀ n) (r' + 1) s hreach'] at hp
        have hG3 := P_g3 hP
        have hbound := hG3 v hvG d hd hcard
        rw [hsc]
        exact hbound)
  exact htail.trans (Real.exp_le_exp.mpr (hexp (t + 1)))

/-- Explicit first-failure union bound for `G1b` across all certified rounds
and all grid vertices. -/
noncomputable def bG1b (n : ℕ) : ℝ :=
  (R₀ n : ℝ) * ((RawNibbleTarget.grid n).card : ℝ) * Real.exp (-((n : ℝ) ^ (eta0 / 10)))

theorem g1b_componentMass_sum_le :
    ∀ᶠ n in atTop,
      (∑ t ∈ Finset.range (R₀ n), componentMass compSet (compPred n) n t Comp.g1b) ≤
        bG1b n := by
  filter_upwards [g1b_vertex_stopped_tail_le, certifiedSchedule_setup cutoff0 eta0]
    with n hvert hsetup
  obtain ⟨_, _, hinc, hshort⟩ := hsetup
  let plan := certifiedPlan cutoff0 eta0 n
  let D := (shortDirections (aStar0 n)).filter (fun d => cutoff0 < directionSize d)
  let Q (v : Point) (q : ℕ) (s : State) : Prop :=
    (((shortDirections (aStar0 n)).filter (fun d =>
      cutoff0 < directionSize d ∧ (lineSupport (sc₀ n).grid v d ∩ s.raw).Nonempty)).card : ℝ) ≤
      medCap n
  have hround : ∀ t ∈ Finset.range (R₀ n),
      componentMass compSet (compPred n) n t Comp.g1b ≤
        ((RawNibbleTarget.grid n).card : ℝ) * Real.exp (-((n : ℝ) ^ (eta0 / 10))) := by
    intro t _
    have hcomp_eq : componentMass compSet (compPred n) n t Comp.g1b =
        stoppedFailureMass (sc₀ n) (P n) (G1b n) t := by
      unfold componentMass P compPred
      rfl
    rw [hcomp_eq]
    have hG1b_eq : G1b n = fun q s => ∀ v ∈ RawNibbleTarget.grid n, Q v q s := rfl
    rw [hG1b_eq]
    have hunion := stoppedFailureMass_le_finset (RawNibbleTarget.grid n) (P n) Q
      (sc₀ n) t hinc hshort
    refine hunion.trans ?_
    have hterm : ∀ v ∈ RawNibbleTarget.grid n,
        stoppedFailureMass (sc₀ n) (P n) (Q v) t ≤ Real.exp (-((n : ℝ) ^ (eta0 / 10))) := by
      intro v hv
      refine le_trans ?_ (hvert t v hv)
      unfold stoppedFailureMass
      apply expectationFrom_le_of_reachable (sc₀ n) _ _ (t + 1) 0 initial
        (fun j _ _ => hinc j) (fun j _ _ => hshort j) (fun _ => zero_le_one)
      intro out _
      by_cases h : GoodPrefix (sc₀ n) (P n) t out ∧ ¬ Q v (t + 1) out
      · have hg : goodBefore (sc₀ n) (P n) (t + 1) (t + 1) out :=
          (goodBefore_target (sc₀ n) (P n) (t + 1) out).mpr (by simpa using h.1)
        have hlt : medCap n <
            ((D.filter fun d => (lineSupport plan.grid v d ∩ out.raw).Nonempty).card : ℝ) := by
          have hnot := h.2
          dsimp only [Q] at hnot
          have hgrid : (sc₀ n).grid = plan.grid := by
            dsimp only [sc₀]
            rw [← schedule_certifiedPlan_eq n]
            exact schedule_plan_grid plan
          have hf : D.filter (fun d => (lineSupport plan.grid v d ∩ out.raw).Nonempty) =
              (shortDirections (aStar0 n)).filter (fun d =>
                cutoff0 < directionSize d ∧ (lineSupport (sc₀ n).grid v d ∩ out.raw).Nonempty) := by
            ext d
            simp only [D, Finset.mem_filter, hgrid, and_assoc]
          rw [hf]
          exact lt_of_not_ge hnot
        rw [ite_eq_left h, ite_eq_left ⟨hg, hlt.le⟩]
      · rw [ite_eq_right h]
        split_ifs <;> norm_num
    calc
      ∑ v ∈ RawNibbleTarget.grid n, stoppedFailureMass (sc₀ n) (P n) (Q v) t
        ≤ ∑ _v ∈ RawNibbleTarget.grid n, Real.exp (-((n : ℝ) ^ (eta0 / 10))) :=
          Finset.sum_le_sum hterm
      _ = ((RawNibbleTarget.grid n).card : ℝ) * Real.exp (-((n : ℝ) ^ (eta0 / 10))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  calc
    ∑ t ∈ Finset.range (R₀ n), componentMass compSet (compPred n) n t Comp.g1b
      ≤ ∑ _t ∈ Finset.range (R₀ n),
          ((RawNibbleTarget.grid n).card : ℝ) * Real.exp (-((n : ℝ) ^ (eta0 / 10))) :=
        Finset.sum_le_sum hround
    _ = bG1b n := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, bG1b, mul_assoc]

theorem bG1b_tendsto_zero : Tendsto bG1b atTop (𝓝 0) := by
  change Tendsto (fun n => (certifiedRounds eta0 n : ℝ) *
    ((RawNibbleTarget.grid n).card : ℝ) * Real.exp (-((n : ℝ) ^ (eta0 / 10)))) atTop (𝓝 0)
  simpa only [add_zero] using NibbleConcreteG3G4Closure.sMed_certified_union_tendsto_zero 0

end G1bFirstFailure

section DmedFirstFailure

private theorem dMed_tail_of_g3_plan_aux (plan : Plan) (q A0 aStar : ℕ) (v : Point)
    (sc : Schedule) (hsc : sc = schedule plan)
    (active : ℕ → State → Prop) (k floor : ℕ → ℝ) (threshold : ℝ) (hA0 : 20 ≤ A0)
    (hinc : ∀ r, 0 ≤ plan.increment r) (hk : ∀ r, 0 ≤ k r) (hf : ∀ r, 0 ≤ floor r)
    (hactive : ∀ r s bits, active (r + 1) (transition sc r s bits) → active r s)
    (hG3 : ∀ r < q, ∀ s, Reachable sc r 0 initial s → active r s →
      ∀ d ∈ (shortDirections aStar).filter (fun d => A0 < directionSize d),
        (lineVertices plan.grid v d ∩ s.raw).card ≤ 1 →
        hittingWeight sc r s (lineVertices plan.grid v d) ≤
          k r * ((lineVertices (plan.grid ∩ plan.rectangle r) v d).card : ℝ) / plan.side + floor r) :
    let medDirs := (shortDirections aStar).filter (fun d => A0 < directionSize d)
    expectationFrom sc (fun out =>
        if active q out ∧
            threshold ≤ ∑ d ∈ medDirs, (1 / (directionSize d : ℝ)) *
              NibbleMedSupermartingale.hitInd (lineSupport sc.grid v d) out
        then (1 : ℝ) else 0) q 0 initial ≤
      Real.exp (-(20 * threshold) +
        ∑ r ∈ Finset.range q, ∑ d ∈ medDirs,
          (40 / (directionSize d : ℝ)) * g3HitCap plan v k floor r d) := by
  subst hsc
  intro medDirs
  have hshort : ∀ r v', 0 ≤ (schedule plan).shortSurvival r v' := fun r v' =>
    (shortWeight_pos plan r v').le
  exact NibbleMedSupermartingale.dMed_tail_le (schedule plan) q A0 aStar v active
    (g3HitCap plan v k floor) threshold hA0 hinc hshort
    (fun r d _ => g3HitCap_nonneg plan v k floor r d (hinc r) (hk r) (hf r))
    hactive (g3_first_hit_history plan q v medDirs active k floor hinc hG3)

/-- Unconditional single-vertex stopped tail bound for `Dmed` at round `t + 1`. -/
theorem dmed_vertex_stopped_tail_le :
    ∀ᶠ n in atTop, ∀ (t : ℕ) (v : Point), v ∈ RawNibbleTarget.grid n →
      expectationFrom (sc₀ n) (fun s =>
        if goodBefore (sc₀ n) (P n) (t + 1) (t + 1) s ∧
            dmedCoef * Real.log (n : ℝ) ≤
              ∑ d ∈ (shortDirections (aStar0 n)).filter (fun d => cutoff0 < directionSize d),
                (1 / (directionSize d : ℝ)) *
                  NibbleMedSupermartingale.hitInd (lineSupport (sc₀ n).grid v d) s
        then (1 : ℝ) else 0) (t + 1) 0 initial ≤
        Real.exp (320 * B0) * (n : ℝ) ^ (-40 : ℝ) := by
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_cutoff0_le_aStar0,
    certifiedSchedule_setup cutoff0 eta0] with n hn1 hcut hsetup
  obtain ⟨_, _, hinc_sc, _⟩ := hsetup
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_one.trans_le hn1)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hnR
  have haStar_n : aStar0 n ≤ n := aStar0_le_side hn1
  have haStar_ub : (aStar0 n : ℝ) ≤ 2 * (n : ℝ) ^ (eta0 / 4) := by
    have hpow1 : (1 : ℝ) ≤ (n : ℝ) ^ (eta0 / 4) :=
      Real.one_le_rpow hnR (by unfold eta0; norm_num)
    have hceil : (aStar0 n : ℝ) < (n : ℝ) ^ (eta0 / 4) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hharm_sum : ∑ a ∈ Finset.Icc 1 (aStar0 n), (1 / (a : ℝ)) = (harmonic (aStar0 n) : ℝ) := by
    rw [harmonic, Rat.cast_sum]
    refine Finset.sum_bij (fun a _ => a - 1) ?_ ?_ ?_ ?_
    · intro a ha; rw [Finset.mem_Icc] at ha; rw [Finset.mem_range]; omega
    · intro a₁ ha₁ a₂ ha₂ h; rw [Finset.mem_Icc] at ha₁ ha₂; omega
    · intro k hk; rw [Finset.mem_range] at hk
      exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro a ha
      rw [Finset.mem_Icc] at ha
      have hsub : ((a - 1 : ℕ) : ℝ) + 1 = (a : ℝ) := by exact_mod_cast (Nat.sub_add_cancel ha.1)
      simp [hsub]
  have h1_mem : 1 ∈ Finset.Icc 1 (aStar0 n) :=
    Finset.mem_Icc.mpr ⟨le_rfl, (by norm_num [cutoff0] : 1 ≤ cutoff0).trans hcut⟩
  have hsub_ioc : Finset.Ioc cutoff0 (aStar0 n) ⊆ (Finset.Icc 1 (aStar0 n)).erase 1 := by
    intro a ha
    rw [Finset.mem_Ioc] at ha
    have hcut0 : 1 ≤ cutoff0 := by norm_num [cutoff0]
    refine Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, ha.2⟩⟩
  have hrec_ioc : (∑ a ∈ Finset.Ioc cutoff0 (aStar0 n), (1 / (a : ℝ))) ≤ Real.log (n : ℝ) := by
    have h1 : (∑ a ∈ Finset.Ioc cutoff0 (aStar0 n), (1 / (a : ℝ))) ≤
        ∑ a ∈ (Finset.Icc 1 (aStar0 n)).erase 1, (1 / (a : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_ioc fun _ _ _ => by positivity
    have h2 : (∑ a ∈ (Finset.Icc 1 (aStar0 n)).erase 1, (1 / (a : ℝ))) =
        (harmonic (aStar0 n) : ℝ) - 1 := by
      have hsum_er := Finset.add_sum_erase (Finset.Icc 1 (aStar0 n)) (fun a => (1 / (a : ℝ))) h1_mem
      simp only [Nat.cast_one, div_one] at hsum_er
      linarith [hharm_sum]
    have hharm := harmonic_le_one_add_log (aStar0 n)
    have haStar_pos : (0 : ℝ) < aStar0 n := by
      exact_mod_cast (lt_of_lt_of_le (by norm_num [cutoff0] : 0 < cutoff0) hcut)
    have hlog_le : Real.log (aStar0 n : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log haStar_pos (by exact_mod_cast haStar_n)
    linarith
  intro t v hvG
  have hsc : sc₀ n = schedule (certifiedPlan cutoff0 eta0 n) := (schedule_certifiedPlan_eq n).symm
  have htail := dMed_tail_of_g3_plan_aux (certifiedPlan cutoff0 eta0 n) (t + 1) cutoff0 (aStar0 n) v
    (sc₀ n) hsc (fun r s => goodBefore (sc₀ n) (P n) (t + 1) r s)
    (fun _ => g3K) (fun _ => g3Floor n) (dmedCoef * Real.log (n : ℝ)) (by norm_num [cutoff0])
    (fun r => certifiedPlan_increment_nonneg n r)
    (fun _ => g3K_nonneg) (fun _ => g3Floor_nonneg n)
    (fun r s bits hact => goodBefore_mono (sc₀ n) (P n) (t + 1) r s bits hact)
    (fun r hr s hreach hact d hd hcard => by
      cases r with
      | zero =>
        have hs0 : s = initial := eq_initial_of_reachable_zero hreach
        rw [hs0, hsc]
        exact hittingWeight_initial_le_g3 n v d
      | succ r' =>
        have hreach' : Reachable (sc₀ n) (r' + 1) 0 initial s := hreach
        have hgood_lt : GoodPrefix (sc₀ n) (P n) (r' + 1) s :=
          (goodBefore_of_lt (sc₀ n) (P n) hr s).mp hact
        have hP : P n (r' + 1) s := by
          have hp := hgood_lt r' (Nat.lt_succ_self r')
          rwa [reachable_replay (sc₀ n) (r' + 1) s hreach'] at hp
        exact P_g3 hP v hvG d hd hcard)
  let D := (shortDirections (aStar0 n)).filter (fun d => cutoff0 < directionSize d)
  let plan := certifiedPlan cutoff0 eta0 n
  have hB0_nn : 0 ≤ B0 := B0_nonneg
  have hden : densityBound0 ≤ B0 := densityBound0_le_B0
  have hden_nn : 0 ≤ densityBound0 := by norm_num [densityBound0]
  have hpref : (∑ r ∈ Finset.range (t + 1), plan.increment r) ≤ B0 := by
    simpa only [plan, certifiedPlan_increment_eq] using
      certifiedSchedule_prefix_increment_le_B0 n (t + 1) hn1
  have hmain_sum :
      (∑ d ∈ D, (40 / (directionSize d : ℝ)) * (g3K * load plan v d (t + 1))) ≤
        321 * B0 * Real.log (n : ℝ) := by
    calc
      (∑ d ∈ D, (40 / (directionSize d : ℝ)) * (g3K * load plan v d (t + 1)))
        ≤ ∑ d ∈ D, (40 / (directionSize d : ℝ)) * (g3K * (2 * densityBound0 / (directionSize d : ℝ))) := by
          refine Finset.sum_le_sum fun d hd => ?_
          obtain ⟨hd_s, ha⟩ := Finset.mem_filter.mp hd
          obtain ⟨hsize, hprim, _⟩ := NibbleMedDirectionBudget.mem_shortDirections_iff.mp hd_s
          have hload := certifiedPlan_line_load_le cutoff0 eta0 n (t + 1) v d hprim
            ((Nat.zero_le cutoff0).trans_lt ha) (hsize.trans haStar_n)
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hload g3K_nonneg) (by positivity)
      _ ≤ ∑ a ∈ Finset.Ioc cutoff0 (aStar0 n),
            4 * (a : ℝ) * ((40 / (a : ℝ)) * (g3K * (2 * densityBound0 / (a : ℝ)))) :=
          med_shell_sum_le (aStar0 n) cutoff0 _
            (fun a _ => mul_nonneg (by positivity)
              (mul_nonneg g3K_nonneg (div_nonneg (mul_nonneg (by norm_num) hden_nn) (Nat.cast_nonneg a))))
      _ = (320 * g3K * densityBound0) * ∑ a ∈ Finset.Ioc cutoff0 (aStar0 n), (1 / (a : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a ha => ?_
          have ha_pos : (a : ℝ) ≠ 0 := by
            exact_mod_cast ((Nat.zero_le cutoff0).trans_lt (Finset.mem_Ioc.mp ha).1).ne'
          field_simp [ha_pos]
          ring
      _ ≤ (320 * g3K * densityBound0) * Real.log (n : ℝ) :=
          mul_le_mul_of_nonneg_left hrec_ioc (mul_nonneg (mul_nonneg (by norm_num) g3K_nonneg) hden_nn)
      _ ≤ (321 * B0) * Real.log (n : ℝ) := by
          have hcoef : 320 * g3K * densityBound0 ≤ 321 * B0 := by
            have hg3k_le : g3K ≤ 321 / 320 := by norm_num [g3K, eta0]
            calc
              320 * g3K * densityBound0 ≤ 320 * (321 / 320) * B0 :=
                mul_le_mul (mul_le_mul_of_nonneg_left hg3k_le (by norm_num)) hden hden_nn (by norm_num)
              _ = 321 * B0 := by ring
          exact mul_le_mul_of_nonneg_right hcoef hlog_nn
  have hfloor_dir :
      (∑ d ∈ D, (40 / (directionSize d : ℝ))) ≤ 320 * (n : ℝ) ^ (eta0 / 4) := by
    calc
      (∑ d ∈ D, (40 / (directionSize d : ℝ)))
        ≤ ∑ a ∈ Finset.Ioc cutoff0 (aStar0 n), 4 * (a : ℝ) * (40 / (a : ℝ)) :=
          med_shell_sum_le (aStar0 n) cutoff0 _ (fun _ _ => by positivity)
      _ = ∑ _a ∈ Finset.Ioc cutoff0 (aStar0 n), (160 : ℝ) := by
          refine Finset.sum_congr rfl fun a ha => ?_
          have ha_pos : (a : ℝ) ≠ 0 := by
            exact_mod_cast ((Nat.zero_le cutoff0).trans_lt (Finset.mem_Ioc.mp ha).1).ne'
          field_simp [ha_pos]
          ring
      _ ≤ 160 * (aStar0 n : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, mul_comm]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le (aStar0 n) cutoff0) (by norm_num)
      _ ≤ 160 * (2 * (n : ℝ) ^ (eta0 / 4)) := mul_le_mul_of_nonneg_left haStar_ub (by norm_num)
      _ = 320 * (n : ℝ) ^ (eta0 / 4) := by ring
  have hfloor_sum :
      (∑ d ∈ D, (40 / (directionSize d : ℝ))) *
          (∑ r ∈ Finset.range (t + 1), plan.increment r * g3Floor n) ≤
        320 * B0 := by
    have hfl_r : (∑ r ∈ Finset.range (t + 1), plan.increment r * g3Floor n) ≤
        B0 * (n : ℝ) ^ (-(eta0 / 4)) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hpref (g3Floor_nonneg n)
    have hpow_cancel : (n : ℝ) ^ (eta0 / 4) * (n : ℝ) ^ (-(eta0 / 4)) = 1 := by
      rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero]
    calc
      _ ≤ (320 * (n : ℝ) ^ (eta0 / 4)) * (B0 * (n : ℝ) ^ (-(eta0 / 4))) :=
          mul_le_mul hfloor_dir hfl_r
            (Finset.sum_nonneg fun r _ => mul_nonneg (certifiedPlan_increment_nonneg n r) (g3Floor_nonneg n))
            (by positivity)
      _ = 320 * B0 * ((n : ℝ) ^ (eta0 / 4) * (n : ℝ) ^ (-(eta0 / 4))) := by ring
      _ = 320 * B0 := by rw [hpow_cancel, mul_one]
  have hexp_sum_le :
      (∑ r ∈ Finset.range (t + 1), ∑ d ∈ D,
          (40 / (directionSize d : ℝ)) * g3HitCap plan v (fun _ => g3K) (fun _ => g3Floor n) r d) ≤
        321 * B0 * Real.log (n : ℝ) + 320 * B0 := by
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ d ∈ D, (40 / (directionSize d : ℝ)) *
            (g3K * load plan v d (t + 1) + ∑ r ∈ Finset.range (t + 1), plan.increment r * g3Floor n) := by
          refine Finset.sum_le_sum fun d _ => ?_
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left
            (g3HitCap_sum_le plan (t + 1) v d (fun _ => g3K) (fun _ => g3Floor n) g3K
              (fun r _ => certifiedPlan_increment_nonneg n r) (fun _ _ => le_rfl))
            (by positivity)
      _ = (∑ d ∈ D, (40 / (directionSize d : ℝ)) * (g3K * load plan v d (t + 1))) +
            (∑ d ∈ D, (40 / (directionSize d : ℝ))) *
              (∑ r ∈ Finset.range (t + 1), plan.increment r * g3Floor n) := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
      _ ≤ _ := add_le_add hmain_sum hfloor_sum
  have hexp_arg_le :
      -(20 * (dmedCoef * Real.log (n : ℝ))) +
          (∑ r ∈ Finset.range (t + 1), ∑ d ∈ D,
            (40 / (directionSize d : ℝ)) * g3HitCap plan v (fun _ => g3K) (fun _ => g3Floor n) r d) ≤
        (-40 : ℝ) * Real.log (n : ℝ) + 320 * B0 := by
    have hcoeff : -(20 * dmedCoef) + 321 * B0 ≤ (-40 : ℝ) := by
      unfold dmedCoef
      linarith [hB0_nn]
    have hmul_log := mul_le_mul_of_nonneg_right hcoeff hlog_nn
    linarith [hexp_sum_le, hmul_log]
  have hpow_eq : Real.exp ((-40 : ℝ) * Real.log (n : ℝ) + 320 * B0) =
      Real.exp (320 * B0) * (n : ℝ) ^ (-40 : ℝ) := by
    rw [Real.exp_add, mul_comm (Real.exp ((-40 : ℝ) * Real.log (n : ℝ))),
      Real.rpow_def_of_pos hn_pos, mul_comm (-40 : ℝ)]
  exact htail.trans ((Real.exp_le_exp.mpr hexp_arg_le).trans_eq hpow_eq)

/-- Explicit unconditional first-failure union bound for `Comp.dmed`. -/
noncomputable def bDmed (n : ℕ) : ℝ :=
  (R₀ n : ℝ) * ((RawNibbleTarget.grid n).card : ℝ) * (Real.exp (320 * B0) * (n : ℝ) ^ (-40 : ℝ))

theorem dmed_componentMass_sum_le :
    ∀ᶠ n in atTop,
      (∑ t ∈ Finset.range (R₀ n), componentMass compSet (compPred n) n t Comp.dmed) ≤
        bDmed n := by
  filter_upwards [dmed_vertex_stopped_tail_le, certifiedSchedule_setup cutoff0 eta0]
    with n hvert hsetup
  obtain ⟨_, _, hinc, hshort⟩ := hsetup
  let D := (shortDirections (aStar0 n)).filter (fun d => cutoff0 < directionSize d)
  let Q (v : Point) (q : ℕ) (s : State) : Prop :=
    (∑ d ∈ D, (1 / (directionSize d : ℝ)) *
      NibbleMedSupermartingale.hitInd (lineSupport (sc₀ n).grid v d) s) ≤
      dmedCoef * Real.log (n : ℝ)
  have hround : ∀ t ∈ Finset.range (R₀ n),
      componentMass compSet (compPred n) n t Comp.dmed ≤
        ((RawNibbleTarget.grid n).card : ℝ) * (Real.exp (320 * B0) * (n : ℝ) ^ (-40 : ℝ)) := by
    intro t _
    have hcomp_eq : componentMass compSet (compPred n) n t Comp.dmed =
        stoppedFailureMass (sc₀ n) (P n) (Dmed n) t := rfl
    rw [hcomp_eq]
    have hDmed_eq : Dmed n = fun q s => ∀ v ∈ RawNibbleTarget.grid n, Q v q s := rfl
    rw [hDmed_eq]
    refine (stoppedFailureMass_le_finset (RawNibbleTarget.grid n) (P n) Q (sc₀ n) t hinc hshort).trans ?_
    have hterm : ∀ v ∈ RawNibbleTarget.grid n,
        stoppedFailureMass (sc₀ n) (P n) (Q v) t ≤ Real.exp (320 * B0) * (n : ℝ) ^ (-40 : ℝ) := by
      intro v hv
      refine le_trans ?_ (hvert t v hv)
      unfold stoppedFailureMass
      apply expectationFrom_le_of_reachable (sc₀ n) _ _ (t + 1) 0 initial
        (fun j _ _ => hinc j) (fun j _ _ => hshort j) (fun _ => zero_le_one)
      intro out _
      by_cases h : GoodPrefix (sc₀ n) (P n) t out ∧ ¬ Q v (t + 1) out
      · have hg : goodBefore (sc₀ n) (P n) (t + 1) (t + 1) out :=
          (goodBefore_target (sc₀ n) (P n) (t + 1) out).mpr (by simpa using h.1)
        have hlt : dmedCoef * Real.log (n : ℝ) < ∑ d ∈ D, (1 / (directionSize d : ℝ)) *
            NibbleMedSupermartingale.hitInd (lineSupport (sc₀ n).grid v d) out :=
          lt_of_not_ge h.2
        rw [ite_eq_left h, ite_eq_left ⟨hg, hlt.le⟩]
      · rw [ite_eq_right h]
        split_ifs <;> norm_num
    calc
      ∑ v ∈ RawNibbleTarget.grid n, stoppedFailureMass (sc₀ n) (P n) (Q v) t
        ≤ ∑ _v ∈ RawNibbleTarget.grid n, Real.exp (320 * B0) * (n : ℝ) ^ (-40 : ℝ) :=
          Finset.sum_le_sum hterm
      _ = ((RawNibbleTarget.grid n).card : ℝ) * (Real.exp (320 * B0) * (n : ℝ) ^ (-40 : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  calc
    ∑ t ∈ Finset.range (R₀ n), componentMass compSet (compPred n) n t Comp.dmed
      ≤ ∑ _t ∈ Finset.range (R₀ n),
          ((RawNibbleTarget.grid n).card : ℝ) * (Real.exp (320 * B0) * (n : ℝ) ^ (-40 : ℝ)) :=
        Finset.sum_le_sum hround
    _ = bDmed n := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, bDmed, mul_assoc]

theorem bDmed_tendsto_zero : Tendsto bDmed atTop (𝓝 0) := by
  refine tendsto_zero_of_eventually_nonneg_le
    (Eventually.of_forall fun n => by unfold bDmed; positivity) ?_
    (NibbleConcreteG3G4Closure.sMed_log_union_tendsto_zero (320 * B0))
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  unfold bDmed R₀
  have hrpow : (n : ℝ) ^ (-40 : ℝ) ≤ (n : ℝ) ^ (-20 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)
  gcongr

end DmedFirstFailure

section G1aCalibrationAndEventOne

private theorem sc₀_grid_eq (n : ℕ) : (sc₀ n).grid = RawNibbleTarget.grid n := by
  have h : ∀ (st : List NibblePlanSubdivision.Stage) (c : ℕ) (η : ℝ) (m : ℕ),
      (subdividedSchedule st c η m).grid = RawNibbleTarget.grid m := fun _ _ _ _ => rfl
  dsimp only [sc₀]
  rw [certifiedSchedule, NibbleRectanglePlan.rectangleSchedule]
  exact h _ cutoff0 eta0 n

private theorem sc₀_side_eq (n : ℕ) : (sc₀ n).side = n := by
  have h : ∀ (st : List NibblePlanSubdivision.Stage) (c : ℕ) (η : ℝ) (m : ℕ),
      (subdividedSchedule st c η m).side = m := fun _ _ _ _ => rfl
  dsimp only [sc₀]
  rw [certifiedSchedule, NibbleRectanglePlan.rectangleSchedule]
  exact h _ cutoff0 eta0 n

/-- The calibrated finite test family has cardinality at most `n ^ 6`. -/
theorem certified_codedChecks_card_le (n : ℕ) :
    (codedChecks (sc₀ n).grid (sc₀ n).grid).card ≤ n ^ 6 := by
  rw [sc₀_grid_eq n]
  exact standardGrid_codedChecks_card_le n (RawNibbleTarget.grid n)

/-- **Geometric coverage of `G1a` over empty, singleton, and `≥ 2`-point grid traces.**
For every off-line center `w ∈ (sc₀ n).grid` and any two points `o, u` with `det o u w ≠ 0`,
`G1a n t s` bounds `hittingWeight` on `hittingVertices (sc₀ n).grid w (lineTrace (sc₀ n).grid o u)`
by `n^(eta0/20)`. -/
theorem hittingWeight_lineTrace_le_of_G1a {n t : ℕ} {s : State} (hn : 1 ≤ n)
    (hG1a : G1a n t s) {w : Point} (hw : w ∈ (sc₀ n).grid) (o u : Point)
    (hOff : det o u w ≠ 0) :
    hittingWeight (sc₀ n) t s
        (hittingVertices (sc₀ n).grid w (lineTrace (sc₀ n).grid o u)) ≤
      (n : ℝ) ^ (eta0 / 20) := by
  have hou : o ≠ u := by
    rintro rfl
    exact hOff (det_self_left_eq_zero o w)
  rcases (lineTrace (sc₀ n).grid o u).eq_empty_or_nonempty with hempty | hne
  · have hE : hittingVertices (sc₀ n).grid w (lineTrace (sc₀ n).grid o u) = ∅ := by
      rw [hempty]
      ext x
      simp [hittingVertices]
    rw [hE]
    have hhw0 : hittingWeight (sc₀ n) t s ∅ = 0 := by
      simp [hittingWeight, eligible]
    rw [hhw0]
    positivity
  · by_cases hcard : (lineTrace (sc₀ n).grid o u).card = 1
    · obtain ⟨a, haEq⟩ := Finset.card_eq_one.mp hcard
      have ha_mem : a ∈ lineTrace (sc₀ n).grid o u := haEq ▸ Finset.mem_singleton_self a
      have haG : a ∈ (sc₀ n).grid := (Finset.mem_filter.mp ha_mem).1
      have haw : w ∉ codedTrace (sc₀ n).grid a a := by
        rw [codedTrace, ite_eq_left rfl, ← haEq]
        exact fun hwL => hOff (Finset.mem_filter.mp hwL).2
      have hj : (w, a, a) ∈ codedChecks (sc₀ n).grid (sc₀ n).grid := by
        unfold codedChecks
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_inter.mpr ⟨hw, hw⟩,
            Finset.mem_product.mpr ⟨haG, haG⟩⟩, haw⟩
      have htr : codedTrace (sc₀ n).grid a a = lineTrace (sc₀ n).grid o u := by
        rw [codedTrace, ite_eq_left rfl, haEq]
      simpa only [htr] using hG1a (w, a, a) hj
    · obtain ⟨a, _, b, _, hj, htr⟩ :=
        exists_codedCheck_of_nonempty_lineTrace (sc₀ n).grid hw hou hOff hne
      simpa only [htr] using hG1a (w, a, b) hj

/-- Geometric coverage of `G1a` for any primitive lattice line
`lineVertices (sc₀ n).grid base dir` avoiding `w ∈ (sc₀ n).grid`. -/
theorem hittingWeight_primitiveLine_le_of_G1a {n t : ℕ} {s : State} (hn : 1 ≤ n)
    (hG1a : G1a n t s) {w : Point} (hw : w ∈ (sc₀ n).grid) (base dir : Point)
    (hOff : PrimitiveLineDivisors.detFromLine base dir w ≠ 0) :
    hittingWeight (sc₀ n) t s
        (hittingVertices (sc₀ n).grid w (lineVertices (sc₀ n).grid base dir)) ≤
      (n : ℝ) ^ (eta0 / 20) := by
  rw [lineVertices_eq_lineTrace_pointAt_one]
  rw [detFromLine_eq_det_pointAt_one] at hOff
  exact hittingWeight_lineTrace_le_of_G1a hn hG1a hw base (pointAt base dir 1) hOff

/-- **Single-round Event 1 conditional tail bound on `certifiedSchedule`.**
If the **pre-sampling** state `s` at round `t` satisfies `G1a n t s`, then the
**post-sampling** round-`t` draw intersection `|(drawn (sc₀ n) t s …) ∩ H(v, line)| > n^(eta0/10) − 1`
has conditional probability at most `n^6 * exp(-(n^(eta0/10) - 1) + (exp 1 - 1))`. -/
theorem eventOne_certified_round_tail_of_G1a (n t : ℕ) (s : State) (hn : 1 ≤ n)
    (hlong : ∀ v, 0 ≤ s.longSurvival v) (hG1a : G1a n t s) :
    geometricFailureMass (sc₀ n) t s (sc₀ n).grid eta0 ≤
      (n : ℝ) ^ (6 : ℝ) * Real.exp (-((n : ℝ) ^ (eta0 / 10) - 1) + (Real.exp 1 - 1)) := by
  have hside : (sc₀ n).side = n := sc₀_side_eq n
  have hgrid : (sc₀ n).grid = RawNibbleTarget.grid (sc₀ n).side := by
    rw [hside, sc₀_grid_eq n]
  have hinc : 0 ≤ (sc₀ n).increment t := certifiedSchedule_increment_nonneg_all n t
  have hinc_le : (sc₀ n).increment t ≤ ((sc₀ n).side : ℝ) ^ (-eta0 / 5) := by
    rw [hside]
    exact certifiedSchedule_increment_le cutoff0 eta0 n t hn
  have hshort : ∀ v, 0 ≤ (sc₀ n).shortSurvival t v := fun v => by
    dsimp only [sc₀]
    rw [certifiedSchedule, NibbleRectanglePlan.rectangleSchedule]
    exact subdividedSchedule_shortSurvival_nonneg
      (certifiedStages.map (NibbleRectanglePlan.latticeStage n)) cutoff0 eta0 n t v
  have hG1_cov : ∀ v ∈ (sc₀ n).grid, ∀ a b, det a b v ≠ 0 →
      hittingWeight (sc₀ n) t s (hittingVertices (sc₀ n).grid v (lineTrace (sc₀ n).grid a b)) ≤
        ((sc₀ n).side : ℝ) ^ (eta0 / 20) := by
    intro v hv a b hOff
    rw [hside]
    exact hittingWeight_lineTrace_le_of_G1a hn hG1a hv a b hOff
  have hbase := geometric_eventOne_failure_le (sc₀ n) t s (sc₀ n).grid eta0_pos
    (by simpa only [hside] using hn) hgrid Finset.Subset.rfl hinc hinc_le hshort hlong hG1_cov
  simpa only [geometricFailureMass, hside] using hbase

/-- **Accumulated Event 1 tail bound under pre-sampling `G1a`.** -/
theorem eventOne_certified_accumulated_of_G1a (n : ℕ) (hn : 1 ≤ n) :
    (∑ t ∈ Finset.range (R₀ n),
      expectationFrom (sc₀ n)
        (fun s => if G1a n t s then geometricFailureMass (sc₀ n) t s (sc₀ n).grid eta0 else 0)
        t 0 initial) ≤
      (R₀ n : ℝ) *
        ((n : ℝ) ^ (6 : ℝ) * Real.exp (-((n : ℝ) ^ (eta0 / 10) - 1) + (Real.exp 1 - 1))) := by
  have hside : (sc₀ n).side = n := sc₀_side_eq n
  have hgrid : (sc₀ n).grid = RawNibbleTarget.grid (sc₀ n).side := by
    rw [hside, sc₀_grid_eq n]
  have hinc : ∀ t, 0 ≤ (sc₀ n).increment t := fun t => certifiedSchedule_increment_nonneg_all n t
  have hshort : ∀ t v, 0 ≤ (sc₀ n).shortSurvival t v := fun t v => by
    dsimp only [sc₀]
    rw [certifiedSchedule, NibbleRectanglePlan.rectangleSchedule]
    exact subdividedSchedule_shortSurvival_nonneg
      (certifiedStages.map (NibbleRectanglePlan.latticeStage n)) cutoff0 eta0 n t v
  have hinc_le : ∀ t < R₀ n, (sc₀ n).increment t ≤ ((sc₀ n).side : ℝ) ^ (-eta0 / 5) := by
    intro t _
    rw [hside]
    exact certifiedSchedule_increment_le cutoff0 eta0 n t hn
  have hG1 : ∀ t < R₀ n, ∀ s, G1a n t s → ∀ v ∈ (sc₀ n).grid, ∀ a b, det a b v ≠ 0 →
      hittingWeight (sc₀ n) t s (hittingVertices (sc₀ n).grid v (lineTrace (sc₀ n).grid a b)) ≤
        ((sc₀ n).side : ℝ) ^ (eta0 / 20) := by
    intro t _ s hs v hv a b hOff
    rw [hside]
    exact hittingWeight_lineTrace_le_of_G1a hn hs hv a b hOff
  have hacc := accumulated_eventOne_failure_le (sc₀ n) (R₀ n) (G1a n) (fun _ _ => (sc₀ n).grid)
    eta0_pos (by simpa only [hside] using hn) hgrid hinc hshort hinc_le
    (fun _ _ _ _ => Finset.Subset.rfl) hG1
  simpa only [hside] using hacc

/-- Unconditional round-0 validity of the calibrated `G1a` predicate (`s = initial`),
proved via `hitting_set_bound` + `DivisorPowerBound.tauSup_le_rpow`. -/
theorem eventually_G1a_initial : ∀ᶠ n in atTop, G1a n 0 initial :=
  eventually_codedChecks_initial_hittingWeight_le

/-- **Accumulated Event 1 tail bound under the joint good prefix `GoodPrefix (sc₀ n) (P n) t`.**
Round `0` is handled separately by `eventually_G1a_initial` (`GoodPrefix 0` does not supply `G1a`),
while rounds `t ≥ 1` extract `G1a` via `P_of_goodPrefix_succ` and `P_g1a` on reachable states. -/
theorem eventOne_certified_accumulated_of_goodPrefix :
    ∀ᶠ n in atTop,
      (∑ t ∈ Finset.range (R₀ n),
        expectationFrom (sc₀ n)
          (fun s => if GoodPrefix (sc₀ n) (P n) t s then
            geometricFailureMass (sc₀ n) t s (sc₀ n).grid eta0 else 0)
          t 0 initial) ≤
        (R₀ n : ℝ) *
          ((n : ℝ) ^ (6 : ℝ) * Real.exp (-((n : ℝ) ^ (eta0 / 10) - 1) + (Real.exp 1 - 1))) := by
  filter_upwards [eventually_ge_atTop (1 : ℕ), certifiedSchedule_setup cutoff0 eta0,
    eventually_G1a_initial] with n hn1 hsetup hG1a0
  obtain ⟨_, _, hinc, hshort⟩ := hsetup
  refine le_trans ?_ (eventOne_certified_accumulated_of_G1a n hn1)
  refine Finset.sum_le_sum fun t _ => ?_
  apply expectationFrom_le_of_reachable (sc₀ n) _ _ t 0 initial
    (fun j _ _ => hinc j) (fun j _ _ => hshort j) (fun _ => zero_le_one)
  intro s hr
  have hlong := reachable_longSurvival_nonneg (sc₀ n) t 0 initial s hr (fun _ => zero_le_one)
  have hgeom_nn : 0 ≤ geometricFailureMass (sc₀ n) t s (sc₀ n).grid eta0 := by
    unfold geometricFailureMass
    refine Finset.sum_nonneg fun bits _ => mul_nonneg
      (roundLaw_nonneg (sc₀ n) t s bits (hinc t) (hshort t) hlong)
      (by split_ifs <;> norm_num)
  have hG1a_of_good : GoodPrefix (sc₀ n) (P n) t s → G1a n t s := by
    cases t with
    | zero =>
      intro _
      rw [eq_initial_of_reachable_zero hr]
      exact hG1a0
    | succ t' =>
      intro hg
      exact P_g1a (P_of_goodPrefix_succ hr hg)
  by_cases hg : GoodPrefix (sc₀ n) (P n) t s
  · rw [ite_eq_left hg, ite_eq_left (hG1a_of_good hg)]
  · rw [ite_eq_right hg]
    split_ifs <;> linarith

theorem eventOne_certified_accumulated_bound_tendsto_zero :
    Tendsto (fun n : ℕ =>
      (R₀ n : ℝ) * ((n : ℝ) ^ (6 : ℝ) * Real.exp (-((n : ℝ) ^ (eta0 / 10) - 1) + (Real.exp 1 - 1))))
      atTop (𝓝 0) :=
  eventOne_certified_sum_tendsto_zero

/-- **Strongest conditional single-check tail bound for `Comp.g1a` stopped on `goodBefore`.**
Instantiates `NibbleG1aEventOne.g1a_single_check_tail_conditional` at target round `q = t + 1`
with `active r s := goodBefore (sc₀ n) (P n) (t + 1) r s`. Discharges `hactive_mono`,
short survival lower bounds, hitting-set cardinality `≤ n^(1 + eta0/30)`, and open-sum
domination; retains the three unclosed inputs (`hcap`, `hinv_target` via missing
single-step compensator lower-bound transfer, and `hoverlap` via missing `Y` / collinear
pair overlap budget). -/
theorem g1a_single_check_stopped_tail_conditional :
    ∃ C0 : ℝ, 0 < C0 ∧
      ∀ᶠ n in atTop, ∀ (t : ℕ)
        (j : Point × Point × Point) (hj : j ∈ codedChecks (sc₀ n).grid (sc₀ n).grid)
        (E_bound : ℕ → ℝ) (C_E : ℝ),
        (∀ r < t + 1, ∀ s, goodBefore (sc₀ n) (P n) (t + 1) r s →
          ∀ w : (sc₀ n).grid, sampling (sc₀ n) r s w.val ≤ 1 / 2) →
        (∀ out : State, Reachable (sc₀ n) (t + 1) 0 initial out →
          goodBefore (sc₀ n) (P n) (t + 1) (t + 1) out →
          ∀ x ∈ hittingVertices (sc₀ n).grid j.1 (codedTrace (sc₀ n).grid j.2.1 j.2.2),
            OpenFlipWitness.IsOpen (out.raw : Set Point) x →
            1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) (t + 1) out x) ≤ (n : ℝ) ^ (eta0 / 30)) →
        (∀ U : Finset Point,
          U ⊆ hittingVertices (sc₀ n).grid j.1 (codedTrace (sc₀ n).grid j.2.1 j.2.2) →
          U.card ≤ g1aOrder →
          ∀ r < t + 1, ∀ s, goodBefore (sc₀ n) (P n) (t + 1) r s →
            roundOverlapCost (sc₀ n) r s ∅ U ≤ E_bound r) →
        (∑ r ∈ Finset.range (t + 1), E_bound r) ≤ C_E →
        expectationFrom (sc₀ n) (fun out =>
            if goodBefore (sc₀ n) (P n) (t + 1) (t + 1) out ∧
                (n : ℝ) ^ (eta0 / 20) < hittingWeight (sc₀ n) (t + 1) out
                  (hittingVertices (sc₀ n).grid j.1 (codedTrace (sc₀ n).grid j.2.1 j.2.2))
            then (1 : ℝ) else 0) (t + 1) 0 initial ≤
          ((g1aOrder : ℝ) ^ g1aOrder * (max C0 1) ^ g1aOrder * Real.exp C_E) *
            (n : ℝ) ^ (-20 : ℝ) := by
  obtain ⟨C0, hC0, htail⟩ := g1a_single_check_tail_conditional
  refine ⟨C0, hC0, ?_⟩
  filter_upwards [htail] with n hmain
  intro t j hj E_bound C_E hcap hinv_target hoverlap hE_sum
  exact hmain (t + 1) (fun r s => goodBefore (sc₀ n) (P n) (t + 1) r s) j hj E_bound C_E
    (fun r s bits hact => goodBefore_mono (sc₀ n) (P n) (t + 1) r s bits hact)
    hcap hinv_target hoverlap hE_sum

end G1aCalibrationAndEventOne

section G2ReductionToG4

/-- `(G2)` directly on `activeVertices n t`. -/
theorem G2_iff_forall_active (n t : ℕ) (s : State) :
    G2 n t s ↔ ∀ x ∈ activeVertices n t,
      (n : ℝ) ^ (-((249 : ℝ) / 250) - eta0 / 10) ≤ compensator (sc₀ n) t s x :=
  Iff.rfl

/-- **Formal `(G2) ≤ (G4)` first-failure reduction on `activeVertices`.**
On every certified round `t`, the stopped first-failure probability of `Comp.g2`
under the joint good prefix `P n` is bounded above by that of `Comp.g4` for all
sufficiently large `n`. -/
theorem g2_componentMass_le_g4 :
    ∀ᶠ n in atTop, ∀ t : ℕ,
      componentMass compSet (compPred n) n t Comp.g2 ≤
        componentMass compSet (compPred n) n t Comp.g4 := by
  have hPred :
      ∀ᶠ n in atTop,
        let sc := certifiedSchedule cutoff0 eta0 n
        ∀ j s, 0 < j → P n j s → ∀ w ∈ candidates sc j s,
          (n : ℝ) ^ (-((249 : ℝ) / 250) - eta0 / 10) ≤ compensator sc j s w :=
    Filter.Eventually.of_forall fun n j s _ hP w hw => compensator_lower_of_P hP w hw
  filter_upwards [eventually_first_compensator_failure_le_exposures P
    (fun m q _ => activeVertices m q) floorBound_nonneg hPred] with n hmain
  intro t
  have hmain_t := hmain t
  have hP_def : (fun q u => ∀ j ∈ compSet, compPred n j q u) = P n := rfl
  have hLHS :
      componentMass compSet (compPred n) n t Comp.g2 =
        stoppedFailureMass (sc₀ n) (P n)
          (compensatorOK n (sc₀ n) (fun q _ => activeVertices n q)) t := by
    unfold componentMass stoppedFailureMass
    rw [hP_def]
    rfl
  have hRHS :
      expectationFrom (sc₀ n) (fun out =>
          if GoodPrefix (sc₀ n) (P n) t out ∧
              ∃ v ∈ activeVertices n (t + 1), ¬ exposureOK n (sc₀ n) floorBound (t + 1) out v
          then 1 else 0) (t + 1) 0 initial =
        componentMass compSet (compPred n) n t Comp.g4 := by
    unfold componentMass stoppedFailureMass
    rw [hP_def]
    congr 1
    funext out
    have hG4_eq : (¬ compPred n Comp.g4 (t + 1) out) ↔
        ∃ v ∈ activeVertices n (t + 1), ¬ exposureOK n (sc₀ n) floorBound (t + 1) out v := by
      change (¬ ∀ v ∈ activeVertices n (t + 1), exposureOK n (sc₀ n) floorBound (t + 1) out v) ↔ _
      simp only [not_forall, exists_prop]
    simp only [hG4_eq]
  rw [hLHS, ← hRHS]
  exact hmain_t

end G2ReductionToG4

section G1aReductionAndMasterBound

/-- On any `Reachable` state `s` at round `r < q` satisfying `goodBefore (sc₀ n) (P n) q r s`,
all grid sampling probabilities are at most `1 / 2` for sufficiently large `n`, discharging
the moment `hcap` requirement without unreached state quantification. -/
theorem sampling_le_half_of_reachable_goodBefore :
    ∀ᶠ n in atTop, ∀ (q r : ℕ) (s : State),
      r < q → Reachable (sc₀ n) r 0 initial s → goodBefore (sc₀ n) (P n) q r s →
      ∀ w : (sc₀ n).grid, sampling (sc₀ n) r s w.val ≤ 1 / 2 := by
  have hCapSmall : ∀ᶠ (n : ℕ) in atTop, (n : ℝ) ^ (-(11 * eta0 / 10)) ≤ (1 / 2 : ℝ) :=
    ((tendsto_natCast_rpow_neg_atTop (show 0 < 11 * eta0 / 10 by norm_num [eta0])).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h => h.le
  filter_upwards [eventually_ge_atTop (1 : ℕ), hCapSmall] with n hn1 hpow
  intro q r s hr hreach hgood w
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hside_eq : ((sc₀ n).side : ℝ) = n := by exact_mod_cast sc₀_side_eq n
  have hinc : (sc₀ n).increment r ≤ ((sc₀ n).side : ℝ) ^ (-eta0 / 5) := by
    rw [hside_eq]
    exact certifiedSchedule_increment_le cutoff0 eta0 n r hn_pos
  have hG4 : ∀ v ∈ candidates (sc₀ n) r s,
      ((sc₀ n).side : ℝ) ^ (-((249 : ℝ) / 250) - eta0 / 10) ≤ compensator (sc₀ n) r s v := by
    rw [hside_eq]
    cases r with
    | zero =>
      intro v hv
      have hs0 : s = initial := eq_initial_of_reachable_zero hreach
      subst hs0
      exact (activeCompensatedCount_initial n hnR).2.2 v hv
    | succ r' =>
      have hgood_lt : GoodPrefix (sc₀ n) (P n) (r' + 1) s :=
        (goodBefore_of_lt (sc₀ n) (P n) hr s).mp hgood
      have hP := P_of_goodPrefix_succ hreach hgood_lt
      exact compensator_lower_of_P hP
  have hcap := NibbleReplayBridge.G4_sampling_cap (sc₀ n) r s (by rw [hside_eq]; exact hnR)
    eta0_pos alpha_le_one_sub_eta0 hinc hG4 w
  rw [hside_eq] at hcap
  exact hcap.trans hpow

/-- **Single-check tail bound for `Comp.g1a` with target `(G2)` active, discharging both
`hcap` and `hinv_target`.**
Only the reachable historical `hoverlap` bound remains conditional. -/
theorem g1a_single_check_stopped_tail_of_overlap :
    ∃ C0 : ℝ, 0 < C0 ∧
      ∀ᶠ n in atTop, ∀ (t : ℕ)
        (j : Point × Point × Point) (hj : j ∈ codedChecks (sc₀ n).grid (sc₀ n).grid)
        (E_bound : ℕ → ℝ) (C_E : ℝ),
        (∀ U : Finset Point,
          U ⊆ hittingVertices (sc₀ n).grid j.1 (codedTrace (sc₀ n).grid j.2.1 j.2.2) →
          U.card ≤ g1aOrder →
          ∀ r < t + 1, ∀ s, Reachable (sc₀ n) r 0 initial s →
            goodBefore (sc₀ n) (P n) (t + 1) r s →
            roundOverlapCost (sc₀ n) r s ∅ U ≤ E_bound r) →
        (∑ r ∈ Finset.range (t + 1), E_bound r) ≤ C_E →
        expectationFrom (sc₀ n) (fun out =>
            if (goodBefore (sc₀ n) (P n) (t + 1) (t + 1) out ∧ G2 n (t + 1) out) ∧
                (n : ℝ) ^ (eta0 / 20) < hittingWeight (sc₀ n) (t + 1) out
                  (hittingVertices (sc₀ n).grid j.1 (codedTrace (sc₀ n).grid j.2.1 j.2.2))
            then (1 : ℝ) else 0) (t + 1) 0 initial ≤
          ((g1aOrder : ℝ) ^ g1aOrder * (max C0 1) ^ g1aOrder * Real.exp C_E) *
            (n : ℝ) ^ (-20 : ℝ) := by
  obtain ⟨C0, hC0, htail⟩ := g1a_single_check_tail_conditional_reachable
  refine ⟨C0, hC0, ?_⟩
  filter_upwards [htail, sampling_le_half_of_reachable_goodBefore, eventually_ge_atTop (1 : ℕ)]
    with n hmain hcap_good hn1
  intro t j hj E_bound C_E hoverlap hE_sum
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  let active : ℕ → State → Prop := fun r s =>
    r ≤ t + 1 ∧ goodBefore (sc₀ n) (P n) (t + 1) r s ∧ (r = t + 1 → G2 n (t + 1) s)
  have hactive_mono : ∀ r s bits, active (r + 1) (transition (sc₀ n) r s bits) → active r s := by
    rintro r s bits ⟨hr1_le, hgb1, _⟩
    refine ⟨by omega, goodBefore_mono (sc₀ n) (P n) (t + 1) r s bits hgb1, ?_⟩
    intro hr_eq
    omega
  have hcap : ∀ r < t + 1, ∀ s, Reachable (sc₀ n) r 0 initial s → active r s →
      ∀ w : (sc₀ n).grid, sampling (sc₀ n) r s w.val ≤ 1 / 2 := by
    intro r hr s hreach hact w
    exact hcap_good (t + 1) r s hr hreach hact.2.1 w
  have hinv_target : ∀ out : State, Reachable (sc₀ n) (t + 1) 0 initial out → active (t + 1) out →
      ∀ x ∈ hittingVertices (sc₀ n).grid j.1 (codedTrace (sc₀ n).grid j.2.1 j.2.2) ∩
          (sc₀ n).rectangle (t + 1),
        OpenFlipWitness.IsOpen (out.raw : Set Point) x →
        1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) (t + 1) out x) ≤ (n : ℝ) ^ (eta0 / 30) := by
    intro out _ hact x hx _
    have hG2 : G2 n (t + 1) out := hact.2.2 rfl
    have hx_act : x ∈ activeVertices n (t + 1) :=
      rectangle_subset_activeVertices n (t + 1) (Finset.mem_inter.mp hx).2
    have hZ := hG2 x hx_act
    have hside_eq : (sc₀ n).side = n := sc₀_side_eq n
    have hinc_le : (sc₀ n).increment (t + 1) ≤ ((sc₀ n).side : ℝ) ^ (-eta0 / 5) := by
      rw [hside_eq]
      exact certifiedSchedule_increment_le cutoff0 eta0 n (t + 1) hn_pos
    have hinv := NibbleReplayBridge.G4_inv_compensator_le (sc₀ n) (t + 1) out x
      (by rw [hside_eq]; exact hnR) eta0_pos alpha_le_one_sub_eta0 hinc_le
      (by simpa only [hside_eq] using hZ)
    rw [hside_eq] at hinv ⊢
    exact hinv.trans (Real.rpow_le_rpow_of_exponent_le hnR
      (show -(9 * eta0 / 10) ≤ eta0 / 30 by norm_num [eta0]))
  have hov : ∀ U : Finset Point,
      U ⊆ hittingVertices (sc₀ n).grid j.1 (codedTrace (sc₀ n).grid j.2.1 j.2.2) →
      U.card ≤ g1aOrder →
      ∀ r < t + 1, ∀ s, Reachable (sc₀ n) r 0 initial s → active r s →
        roundOverlapCost (sc₀ n) r s ∅ U ≤ E_bound r := by
    intro U hU hUc r hr s hreach hact
    exact hoverlap U hU hUc r hr s hreach hact.2.1
  have hres := hmain (t + 1) active j hj E_bound C_E hactive_mono hcap hinv_target hov hE_sum
  have hact_target : ∀ out, active (t + 1) out ↔
      (goodBefore (sc₀ n) (P n) (t + 1) (t + 1) out ∧ G2 n (t + 1) out) := by
    intro out
    simp only [active, le_rfl, true_and]
    exact ⟨fun ⟨hg, h2⟩ => ⟨hg, h2 trivial⟩, fun ⟨hg, h2⟩ => ⟨hg, fun _ => h2⟩⟩
  simpa only [hact_target] using hres

/-- **Master `G1a` bound relative to `G2` and the overlap-moment remainder.**
Splits `{GoodPrefix t ∧ ¬ G1a (t + 1)}` on target `G2 (t + 1)` failing vs holding, then
unions over `codedChecks`. -/
theorem g1a_componentMass_le_g2_add_of_overlap (C_E : ℝ)
    (hoverlap : ∀ᶠ n in atTop, ∀ t < R₀ n,
      ∀ j ∈ codedChecks (sc₀ n).grid (sc₀ n).grid,
      ∃ E_bound : ℕ → ℝ,
        (∑ r ∈ Finset.range (t + 1), E_bound r) ≤ C_E ∧
        (∀ U : Finset Point,
          U ⊆ hittingVertices (sc₀ n).grid j.1 (codedTrace (sc₀ n).grid j.2.1 j.2.2) →
          U.card ≤ g1aOrder →
          ∀ r < t + 1, ∀ s, Reachable (sc₀ n) r 0 initial s →
            goodBefore (sc₀ n) (P n) (t + 1) r s →
            roundOverlapCost (sc₀ n) r s ∅ U ≤ E_bound r)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ n in atTop, ∀ t < R₀ n,
        componentMass compSet (compPred n) n t Comp.g1a ≤
          componentMass compSet (compPred n) n t Comp.g2 +
            ((codedChecks (sc₀ n).grid (sc₀ n).grid).card : ℝ) * C * (n : ℝ) ^ (-20 : ℝ) := by
  obtain ⟨C0, hC0, hsingle⟩ := g1a_single_check_stopped_tail_of_overlap
  let C : ℝ := (g1aOrder : ℝ) ^ g1aOrder * (max C0 1) ^ g1aOrder * Real.exp C_E
  refine ⟨C, by positivity, ?_⟩
  filter_upwards [hsingle, hoverlap, certifiedSchedule_setup cutoff0 eta0] with n hsin hov hsetup
  obtain ⟨_, _, hinc, hshort⟩ := hsetup
  intro t ht
  let checks := codedChecks (sc₀ n).grid (sc₀ n).grid
  let g2Branch : State → ℝ := fun out =>
    if GoodPrefix (sc₀ n) (P n) t out ∧ ¬ G2 n (t + 1) out then 1 else 0
  let checkBranch : (Point × Point × Point) → State → ℝ := fun j out =>
    if (goodBefore (sc₀ n) (P n) (t + 1) (t + 1) out ∧ G2 n (t + 1) out) ∧
        (n : ℝ) ^ (eta0 / 20) < hittingWeight (sc₀ n) (t + 1) out
          (hittingVertices (sc₀ n).grid j.1 (codedTrace (sc₀ n).grid j.2.1 j.2.2))
    then 1 else 0
  have hpoint : ∀ out : State,
      (if GoodPrefix (sc₀ n) (P n) t out ∧ ¬ G1a n (t + 1) out then (1 : ℝ) else 0) ≤
        g2Branch out + ∑ j ∈ checks, checkBranch j out := by
    intro out
    have hg2_nn : 0 ≤ g2Branch out := by dsimp [g2Branch]; split_ifs <;> norm_num
    have hsum_nn : 0 ≤ ∑ j ∈ checks, checkBranch j out :=
      Finset.sum_nonneg fun j _ => by dsimp [checkBranch]; split_ifs <;> norm_num
    by_cases hfail : GoodPrefix (sc₀ n) (P n) t out ∧ ¬ G1a n (t + 1) out
    · rw [ite_eq_left hfail]
      by_cases hG2 : G2 n (t + 1) out
      · have hnotG1a : ∃ j ∈ checks, (n : ℝ) ^ (eta0 / 20) < hittingWeight (sc₀ n) (t + 1) out
            (hittingVertices (sc₀ n).grid j.1 (codedTrace (sc₀ n).grid j.2.1 j.2.2)) := by
          have h2 := hfail.2
          unfold G1a at h2
          push Not at h2
          exact h2
        obtain ⟨j₀, hj₀, hhw⟩ := hnotG1a
        have hgb : goodBefore (sc₀ n) (P n) (t + 1) (t + 1) out :=
          (goodBefore_target (sc₀ n) (P n) (t + 1) out).mpr (by simpa using hfail.1)
        have hchk1 : checkBranch j₀ out = 1 := by
          dsimp [checkBranch]
          rw [ite_eq_left ⟨⟨hgb, hG2⟩, hhw⟩]
        have hle_sum : (1 : ℝ) ≤ ∑ j ∈ checks, checkBranch j out := by
          rw [← hchk1]
          exact Finset.single_le_sum (f := fun j => checkBranch j out)
            (fun j _ => by dsimp [checkBranch]; split_ifs <;> norm_num) hj₀
        linarith
      · have hg2_1 : g2Branch out = 1 := by
          dsimp [g2Branch]
          rw [ite_eq_left ⟨hfail.1, hG2⟩]
        linarith
    · rw [ite_eq_right hfail]
      exact add_nonneg hg2_nn hsum_nn
  have hcomp_g1a :
      componentMass compSet (compPred n) n t Comp.g1a =
        expectationFrom (sc₀ n)
          (fun out => if GoodPrefix (sc₀ n) (P n) t out ∧ ¬ G1a n (t + 1) out then (1 : ℝ) else 0)
          (t + 1) 0 initial := rfl
  have hcomp_g2 :
      componentMass compSet (compPred n) n t Comp.g2 =
        expectationFrom (sc₀ n) g2Branch (t + 1) 0 initial := rfl
  rw [hcomp_g1a, hcomp_g2]
  have hexp_le := expectationFrom_le_of_le (sc₀ n) _ _ (t + 1) 0 initial
    (fun r _ _ => hinc r) (fun r _ _ v => hshort r v) (fun _ => zero_le_one) hpoint
  rw [SubPoissonMomentClosures.expectationFrom_add, SubPoissonMomentClosures.expectationFrom_sum] at hexp_le
  refine hexp_le.trans (add_le_add le_rfl ?_)
  have hcheck_le : ∀ j ∈ checks,
      expectationFrom (sc₀ n) (checkBranch j) (t + 1) 0 initial ≤ C * (n : ℝ) ^ (-20 : ℝ) := by
    intro j hj
    obtain ⟨E_bound, hE_sum, hE_ov⟩ := hov t ht j hj
    exact hsin t j hj E_bound C_E hE_ov hE_sum
  calc
    ∑ j ∈ checks, expectationFrom (sc₀ n) (checkBranch j) (t + 1) 0 initial
      ≤ ∑ _j ∈ checks, C * (n : ℝ) ^ (-20 : ℝ) := Finset.sum_le_sum hcheck_le
    _ = (checks.card : ℝ) * C * (n : ℝ) ^ (-20 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

/-- **Master `G1a` bound relative to `G4` and the overlap-moment remainder.** -/
theorem g1a_componentMass_le_g4_add_of_overlap (C_E : ℝ)
    (hoverlap : ∀ᶠ n in atTop, ∀ t < R₀ n,
      ∀ j ∈ codedChecks (sc₀ n).grid (sc₀ n).grid,
      ∃ E_bound : ℕ → ℝ,
        (∑ r ∈ Finset.range (t + 1), E_bound r) ≤ C_E ∧
        (∀ U : Finset Point,
          U ⊆ hittingVertices (sc₀ n).grid j.1 (codedTrace (sc₀ n).grid j.2.1 j.2.2) →
          U.card ≤ g1aOrder →
          ∀ r < t + 1, ∀ s, Reachable (sc₀ n) r 0 initial s →
            goodBefore (sc₀ n) (P n) (t + 1) r s →
            roundOverlapCost (sc₀ n) r s ∅ U ≤ E_bound r)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ n in atTop, ∀ t < R₀ n,
        componentMass compSet (compPred n) n t Comp.g1a ≤
          componentMass compSet (compPred n) n t Comp.g4 +
            ((codedChecks (sc₀ n).grid (sc₀ n).grid).card : ℝ) * C * (n : ℝ) ^ (-20 : ℝ) := by
  obtain ⟨C, hC, hg1a⟩ := g1a_componentMass_le_g2_add_of_overlap C_E hoverlap
  refine ⟨C, hC, ?_⟩
  filter_upwards [hg1a, g2_componentMass_le_g4] with n h1 hg2 t ht
  exact (h1 t ht).trans (add_le_add (hg2 t) le_rfl)

/-- The unioned `G1a` moment-tail remainder summed over all certified rounds `R₀ n`
converges to `0`. -/
theorem g1a_remainder_sum_tendsto_zero (C : ℝ) (hC : 0 ≤ C) :
    Tendsto (fun n : ℕ => ∑ _t ∈ Finset.range (R₀ n),
        ((codedChecks (sc₀ n).grid (sc₀ n).grid).card : ℝ) * C * (n : ℝ) ^ (-20 : ℝ))
      atTop (𝓝 0) := by
  let ε1 : ℕ → ℕ → ℝ := fun n _ =>
    ((codedChecks (sc₀ n).grid (sc₀ n).grid).card : ℝ) * C * (n : ℝ) ^ (-20 : ℝ)
  have hlim := certified_round_budget_tendsto_zero (C := C) (b := (14 : ℝ))
    eta0_pos hC (by norm_num [eta0]) ε1 (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
    (Eventually.of_forall fun n t _ => by dsimp [ε1]; positivity)
    (by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1 t _
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn1)
      have hcard : ((codedChecks (sc₀ n).grid (sc₀ n).grid).card : ℝ) ≤ (n : ℝ) ^ (6 : ℝ) := by
        have hnat : ((codedChecks (sc₀ n).grid (sc₀ n).grid).card : ℝ) ≤ (n : ℝ) ^ ((6 : ℕ) : ℝ) := by
          rw [Real.rpow_natCast]
          exact_mod_cast certified_codedChecks_card_le n
        simpa using hnat
      dsimp [ε1]
      simp only [add_zero]
      calc
        ((codedChecks (sc₀ n).grid (sc₀ n).grid).card : ℝ) * C * (n : ℝ) ^ (-20 : ℝ)
          ≤ (n : ℝ) ^ (6 : ℝ) * C * (n : ℝ) ^ (-20 : ℝ) := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hcard hC) (Real.rpow_nonneg hn_pos.le _)
        _ = C * ((n : ℝ) ^ (6 : ℝ) * (n : ℝ) ^ (-20 : ℝ)) := by ring
        _ = C * (n : ℝ) ^ (-14 : ℝ) := by
            rw [← Real.rpow_add hn_pos]
            norm_num)
  simpa only [ε1, add_zero] using hlim

/-- Expansion of the remaining `hoverlap` hypothesis via `g2_roundOverlapCost_le`:
any uniform roundwise shared-long-blocker pair sampling bound on `hittingVertices` pairs
`a ≠ b` closes `roundOverlapCost (sc₀ n) r s ∅ U ≤ (g1aOrder : ℝ) ^ 2 * cap r`. -/
theorem g1a_overlap_of_shared_blocker_pair_cap (n r : ℕ) (s : State)
    (hr_reach : Reachable (sc₀ n) r 0 initial s)
    (U : Finset Point) (hUc : U.card ≤ g1aOrder) {cap : ℝ} (hcap0 : 0 ≤ cap)
    (hpair : ∀ a ∈ U, ∀ b ∈ U, a ≠ b →
      (∑ x ∈ longBlockers (sc₀ n) r s a ∩ longBlockers (sc₀ n) r s b,
        2 * sampling (sc₀ n) r s x) ≤ cap) :
    roundOverlapCost (sc₀ n) r s ∅ U ≤ (g1aOrder : ℝ) ^ 2 * cap := by
  have hinc : 0 ≤ (sc₀ n).increment r := certifiedSchedule_increment_nonneg_all n r
  have hshort : ∀ v, 0 ≤ (sc₀ n).shortSurvival r v := fun v => by
    dsimp only [sc₀]
    rw [certifiedSchedule, NibbleRectanglePlan.rectangleSchedule]
    exact subdividedSchedule_shortSurvival_nonneg
      (certifiedStages.map (NibbleRectanglePlan.latticeStage n)) cutoff0 eta0 n r v
  have hlong := reachable_longSurvival_nonneg (sc₀ n) r 0 initial s hr_reach (fun _ => zero_le_one)
  have hp : ∀ x, 0 ≤ sampling (sc₀ n) r s x := fun x =>
    sampling_nonneg (sc₀ n) r s x hinc (hshort x) (hlong x)
  exact g2_roundOverlapCost_le (sc₀ n) r s U g1aOrder hUc hcap0 hp hpair

end G1aReductionAndMasterBound

section GeneralHoverlapEngine

/-- Unified round-`r` cap on `2 * sampling` over shared long blockers of distinct
grid vertices `a ≠ b`. -/
noncomputable def pairCap (n r : ℕ) : ℝ :=
  2 * (sc₀ n).increment r *
      (g3K * (2 / (cutoff0 : ℝ)) + g3Floor n + (n : ℝ) ^ (-(eta0 / 8))) +
    2 * (n : ℝ) ^ (eta0 / 2) * (n : ℝ) ^ (-(11 * eta0 / 10))

private theorem pairCap_eq_certifiedPairCap (n r : ℕ) :
    pairCap n r = certifiedPairCap n r := by
  unfold pairCap certifiedPairCap g3K g3Floor
  rfl

/-- On any reachable `goodBefore (sc₀ n) (P n) (t + 1) r s` history with `r < t + 1`,
every distinct pair `a ≠ b` in `grid n` satisfies the uniform `pairCap n r` bound
on `longBlockers (sc₀ n) r s a ∩ longBlockers (sc₀ n) r s b`. -/
theorem shared_longBlockers_pair_sum_le_of_goodBefore
    {n t r : ℕ} {s : State} (hn : 1 ≤ n) (hr : r < t + 1)
    (hreach : Reachable (sc₀ n) r 0 initial s)
    (hgood : goodBefore (sc₀ n) (P n) (t + 1) r s)
    {a b : Point} (ha : a ∈ RawNibbleTarget.grid n) (hb : b ∈ RawNibbleTarget.grid n)
    (hab : a ≠ b) :
    (∑ x ∈ longBlockers (sc₀ n) r s a ∩ longBlockers (sc₀ n) r s b,
      2 * sampling (sc₀ n) r s x) ≤ pairCap n r := by
  rw [pairCap_eq_certifiedPairCap]
  have hP_pos : 0 < r → P n r s := fun hr0 => by
    rcases Nat.exists_eq_succ_of_ne_zero hr0.ne' with ⟨r', rfl⟩
    exact P_of_goodPrefix_succ hreach ((goodBefore_of_lt (sc₀ n) (P n) hr s).mp hgood)
  exact shared_longBlockers_pair_sum_le n r s hn hreach
    (fun hr0 => compensator_lower_of_P (hP_pos hr0))
    (fun hr0 v hv d hd hcard => by
      simpa only [g3K, g3Floor] using P_g3 (hP_pos hr0) v hv d hd hcard)
    (fun hr0 => P_g2line (hP_pos hr0))
    (fun hr0 => P_yov (hP_pos hr0))
    ha hb hab

/-- **Unified `hoverlap` engine across all certified rounds.**
For any fixed `k : ℕ`, supplies a constant cross-round budget `C_E` bounding
`roundOverlapCost (sc₀ n) r s takeSet openSet` for all `takeSet, openSet ⊆ grid n`
with cardinality `≤ k`, simultaneously for all `t < R₀ n` and reachable
`goodBefore (sc₀ n) (P n) (t + 1) r s` states. -/
theorem certified_general_hoverlap_explicit (k : ℕ) :
    ∀ᶠ n in atTop, ∀ t < R₀ n,
      ∃ E_bound : ℕ → ℝ,
        (∑ r ∈ Finset.range (t + 1), E_bound r) ≤ certifiedHoverlapCap k ∧
        (∀ takeSet openSet : Finset Point,
          takeSet ⊆ RawNibbleTarget.grid n → openSet ⊆ RawNibbleTarget.grid n →
          takeSet.card ≤ k → openSet.card ≤ k →
          ∀ r < t + 1, ∀ s, Reachable (sc₀ n) r 0 initial s →
            goodBefore (sc₀ n) (P n) (t + 1) r s →
            roundOverlapCost (sc₀ n) r s takeSet openSet ≤ E_bound r) := by
  filter_upwards [eventually_ge_atTop (1 : ℕ), certified_general_hoverlap_sum_le k]
    with n hn1 hsum t ht
  refine ⟨fun r => 2 * (k : ℝ) ^ 2 * (n : ℝ) ^ (-(11 * eta0 / 10)) +
      (k : ℝ) ^ 2 * pairCap n r, ?_, ?_⟩
  · simpa only [pairCap_eq_certifiedPairCap] using hsum t ht
  · intro takeSet openSet _ hopen_grid htake_card hopen_card r hr s hreach hgood
    have hsamp := sampling_bound_of_reachable n r s hn1 hreach fun hr0 => by
      rcases Nat.exists_eq_succ_of_ne_zero hr0.ne' with ⟨r', rfl⟩
      have hP := P_of_goodPrefix_succ hreach ((goodBefore_of_lt (sc₀ n) (P n) hr s).mp hgood)
      exact compensator_lower_of_P hP
    refine general_roundOverlapCost_le (sc₀ n) r s takeSet openSet k
      ((n : ℝ) ^ (-(11 * eta0 / 10))) (pairCap n r) htake_card hopen_card
      (by positivity) ?_ hsamp ?_
    · rw [pairCap_eq_certifiedPairCap]
      exact certifiedPairCap_nonneg n r
    · intro a ha b hb hab
      exact shared_longBlockers_pair_sum_le_of_goodBefore hn1 hr hreach hgood
        (hopen_grid ha) (hopen_grid hb) hab

theorem certified_general_hoverlap (k : ℕ) :
    ∃ C_E : ℝ, 0 ≤ C_E ∧
      ∀ᶠ n in atTop, ∀ t < R₀ n,
        ∃ E_bound : ℕ → ℝ,
          (∑ r ∈ Finset.range (t + 1), E_bound r) ≤ C_E ∧
          (∀ takeSet openSet : Finset Point,
            takeSet ⊆ RawNibbleTarget.grid n → openSet ⊆ RawNibbleTarget.grid n →
            takeSet.card ≤ k → openSet.card ≤ k →
            ∀ r < t + 1, ∀ s, Reachable (sc₀ n) r 0 initial s →
              goodBefore (sc₀ n) (P n) (t + 1) r s →
              roundOverlapCost (sc₀ n) r s takeSet openSet ≤ E_bound r) :=
  ⟨certifiedHoverlapCap k, certifiedHoverlapCap_nonneg k, certified_general_hoverlap_explicit k⟩

/-- Discharges `hoverlap` in `g1a_componentMass_le_g2_add_of_overlap` via
`certified_general_hoverlap g1aOrder`. -/
theorem g1a_componentMass_le_g2_add_remainder :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ n in atTop, ∀ t < R₀ n,
        componentMass compSet (compPred n) n t Comp.g1a ≤
          componentMass compSet (compPred n) n t Comp.g2 +
            ((codedChecks (sc₀ n).grid (sc₀ n).grid).card : ℝ) * C * (n : ℝ) ^ (-20 : ℝ) := by
  obtain ⟨C_E, _, hov⟩ := certified_general_hoverlap g1aOrder
  refine g1a_componentMass_le_g2_add_of_overlap C_E ?_
  filter_upwards [hov] with n hmain t ht j _
  obtain ⟨E_bound, hE_sum, hE_ov⟩ := hmain t ht
  refine ⟨E_bound, hE_sum, fun U hU hUc r hr s hreach hgood => ?_⟩
  have hU_grid : U ⊆ RawNibbleTarget.grid n := by
    intro x hx
    have hxg : x ∈ (sc₀ n).grid := (Finset.mem_filter.mp (hU hx)).1
    rwa [sc₀_grid_eq n] at hxg
  exact hE_ov ∅ U (Finset.empty_subset _) hU_grid (by simp) hUc r hr s hreach hgood

/-- Discharges `hoverlap` in `g1a_componentMass_le_g4_add_of_overlap` via
`certified_general_hoverlap g1aOrder`. -/
theorem g1a_componentMass_le_g4_add_remainder :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ n in atTop, ∀ t < R₀ n,
        componentMass compSet (compPred n) n t Comp.g1a ≤
          componentMass compSet (compPred n) n t Comp.g4 +
            ((codedChecks (sc₀ n).grid (sc₀ n).grid).card : ℝ) * C * (n : ℝ) ^ (-20 : ℝ) := by
  obtain ⟨C, hC, hg1a⟩ := g1a_componentMass_le_g2_add_remainder
  refine ⟨C, hC, ?_⟩
  filter_upwards [hg1a, g2_componentMass_le_g4] with n h1 hg2 t ht
  exact (h1 t ht).trans (add_le_add (hg2 t) le_rfl)

end GeneralHoverlapEngine

section G4MedExposureClosure

/-- Explicit union bound for the medium-exposure half of `Comp.g4` across all
`R₀ n` rounds and `activeVertices n (t + 1)`. -/
noncomputable def bG4Med (n : ℕ) : ℝ :=
  (R₀ n : ℝ) * ((RawNibbleTarget.grid n).card : ℝ) * (n : ℝ) ^ (-20 : ℝ)

theorem bG4Med_tendsto_zero : Tendsto bG4Med atTop (𝓝 0) := by
  unfold bG4Med R₀
  exact NibbleCertifiedG4Closure.sMed_radon_union_tendsto_zero

/-- Under `SourceWavefrontBounds`, the stopped first-failure probability of
`medExposureOK` over `activeVertices n (t + 1)` summed over all `R₀ n` rounds
is bounded by `bG4Med n`. -/
theorem g4_med_componentMass_sum_le
    (hBounds : CertificateConcretePrefixAlpha.SourceWavefrontBounds) :
    ∀ᶠ n in atTop,
      (∑ t ∈ Finset.range (R₀ n),
        stoppedFailureMass (sc₀ n) (P n)
          (fun q s => ∀ v ∈ activeVertices n q, medExposureOK n (sc₀ n) floorBound q s v) t) ≤
        bG4Med n := by
  have hvert := medExposure_vertex_stopped_tail_le hBounds densityBound0_le_B0 P
    (fun n r s _ _ hP v hv d hd hcard => P_g3 hP v hv d hd hcard)
    (fun n r s _ hP w hw => compensator_lower_of_P hP w hw)
    (fun n r s _ hP v hv => P_g1b hP v hv)
    (fun n v d _ => by
      rw [← schedule_certifiedPlan_eq n]
      exact hittingWeight_initial_le_g3 n v d)
  filter_upwards [hvert, certifiedSchedule_setup cutoff0 eta0,
    eventually_ge_atTop (1 : ℕ)] with n hvtail hsetup hn1
  obtain ⟨_, _, hinc, hshort⟩ := hsetup
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_one.trans_le hn1)
  have hround : ∀ t ∈ Finset.range (R₀ n),
      stoppedFailureMass (sc₀ n) (P n)
        (fun q s => ∀ v ∈ activeVertices n q, medExposureOK n (sc₀ n) floorBound q s v) t ≤
        ((RawNibbleTarget.grid n).card : ℝ) * (n : ℝ) ^ (-20 : ℝ) := by
    intro t ht
    have htR : t < R₀ n := Finset.mem_range.mp ht
    have hswap :
        stoppedFailureMass (sc₀ n) (P n)
          (fun q s => ∀ v ∈ activeVertices n q, medExposureOK n (sc₀ n) floorBound q s v) t =
        stoppedFailureMass (sc₀ n) (P n)
          (fun q s => ∀ v ∈ activeVertices n (t + 1), medExposureOK n (sc₀ n) floorBound q s v) t := by
      unfold stoppedFailureMass
      rfl
    rw [hswap]
    refine (stoppedFailureMass_le_finset (activeVertices n (t + 1)) (P n)
      (fun v q s => medExposureOK n (sc₀ n) floorBound q s v) (sc₀ n) t hinc hshort).trans ?_
    have hcard_le : ((activeVertices n (t + 1)).card : ℝ) ≤ ((RawNibbleTarget.grid n).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (activeVertices_subset_grid n (t + 1))
    calc
      ∑ v ∈ activeVertices n (t + 1),
          stoppedFailureMass (sc₀ n) (P n) (fun q s => medExposureOK n (sc₀ n) floorBound q s v) t
        ≤ ∑ _v ∈ activeVertices n (t + 1), (n : ℝ) ^ (-20 : ℝ) := by
          refine Finset.sum_le_sum fun v hv => ?_
          simpa only [floorBound] using hvtail t htR v hv
      _ = ((activeVertices n (t + 1)).card : ℝ) * (n : ℝ) ^ (-20 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((RawNibbleTarget.grid n).card : ℝ) * (n : ℝ) ^ (-20 : ℝ) :=
          mul_le_mul_of_nonneg_right hcard_le (Real.rpow_nonneg hn_pos.le _)
  calc
    ∑ t ∈ Finset.range (R₀ n),
        stoppedFailureMass (sc₀ n) (P n)
          (fun q s => ∀ v ∈ activeVertices n q, medExposureOK n (sc₀ n) floorBound q s v) t
      ≤ ∑ _t ∈ Finset.range (R₀ n), ((RawNibbleTarget.grid n).card : ℝ) * (n : ℝ) ^ (-20 : ℝ) :=
        Finset.sum_le_sum hround
    _ = bG4Med n := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, bG4Med, mul_assoc]

/-- Decomposes `Comp.g4` first-failure mass into its closed medium-exposure term
and remaining long-exposure term. -/
theorem g4_componentMass_le_med_add_long (n t : ℕ)
    (hinc : ∀ j, 0 ≤ (sc₀ n).increment j) (hshort : ∀ j v, 0 ≤ (sc₀ n).shortSurvival j v) :
    componentMass compSet (compPred n) n t Comp.g4 ≤
      stoppedFailureMass (sc₀ n) (P n)
        (fun q s => ∀ v ∈ activeVertices n q, medExposureOK n (sc₀ n) floorBound q s v) t +
      stoppedFailureMass (sc₀ n) (P n)
        (fun q s => ∀ v ∈ activeVertices n q, longExposureOK n (sc₀ n) q s v) t := by
  have hcomp_g4 : componentMass compSet (compPred n) n t Comp.g4 =
      stoppedFailureMass (sc₀ n) (P n) (G4 n) t := by
    unfold componentMass P compPred
    rfl
  rw [hcomp_g4]
  unfold stoppedFailureMass
  dsimp only
  rw [← SubPoissonMomentClosures.expectationFrom_add]
  apply expectationFrom_le_of_reachable (sc₀ n) _ _ (t + 1) 0 initial
    (fun j _ _ => hinc j) (fun j _ _ => hshort j) (fun _ => zero_le_one)
  intro out _
  by_cases h : GoodPrefix (sc₀ n) (P n) t out ∧ ¬ G4 n (t + 1) out
  · rw [ite_eq_left h]
    have hnot : ∃ v ∈ activeVertices n (t + 1),
        ¬ (medExposureOK n (sc₀ n) floorBound (t + 1) out v ∧
            longExposureOK n (sc₀ n) (t + 1) out v) := by
      have h2 := h.2
      unfold G4 at h2
      push Not at h2
      rcases h2 with ⟨v, hv, hex⟩
      exact ⟨v, hv, fun hm => hex ((exposureOK_iff_med_and_long n (sc₀ n) floorBound (t + 1) out v).mpr hm)⟩
    obtain ⟨v, hv, hm⟩ := hnot
    rcases not_and_or.mp hm with hmed | hlong
    · have hmed_fail : ¬ ∀ v ∈ activeVertices n (t + 1),
          medExposureOK n (sc₀ n) floorBound (t + 1) out v := fun hall => hmed (hall v hv)
      have _ := hmed_fail
      have _ := h.1
      split_ifs <;> first | (norm_num; done) | tauto
    · have hlong_fail : ¬ ∀ v ∈ activeVertices n (t + 1),
          longExposureOK n (sc₀ n) (t + 1) out v := fun hall => hlong (hall v hv)
      have _ := hlong_fail
      have _ := h.1
      split_ifs <;> first | (norm_num; done) | tauto
  · rw [ite_eq_right h]
    exact add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)

end G4MedExposureClosure

section G2LineFirstFailure

/-- Single-check stopped tail bound for `Comp.g2line` with target `(G2)` active,
discharging `hcap`, `hinv_le`, and `hoverlap` (via `certified_general_hoverlap g2LineOrder`). -/
theorem g2line_single_check_stopped_tail :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ n in atTop, ∀ t < R₀ n,
        ∀ pq ∈ g2Checks n, aStar0 n < stepSize pq.1 pq.2 →
          expectationFrom (sc₀ n) (fun out =>
              if (goodBefore (sc₀ n) (P n) (t + 1) (t + 1) out ∧ G2 n (t + 1) out) ∧
                  (n : ℝ) ^ (-(eta0 / 8)) < hittingWeight (sc₀ n) (t + 1) out (g2Line n pq)
              then (1 : ℝ) else 0) (t + 1) 0 initial ≤
            C * (n : ℝ) ^ (-25 : ℝ) := by
  obtain ⟨C_g2, hC_pos, htail⟩ := g2line_single_check_tail_reachable
  obtain ⟨C_E, hCE_nn, hov⟩ := certified_general_hoverlap g2LineOrder
  refine ⟨C_g2 * Real.exp C_E, by positivity, ?_⟩
  filter_upwards [htail, hov, sampling_le_half_of_reachable_goodBefore,
    eventually_ge_atTop (1 : ℕ)] with n hmain hOV hcap_good hn1
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  intro t ht pq hpq hstep
  obtain ⟨E_bound, hE_sum, hE_ov⟩ := hOV t ht
  let active : ℕ → State → Prop := fun r s =>
    r ≤ t + 1 ∧ goodBefore (sc₀ n) (P n) (t + 1) r s ∧ (r = t + 1 → G2 n (t + 1) s)
  have hactive_mono : ∀ r s bits, active (r + 1) (transition (sc₀ n) r s bits) → active r s := by
    rintro r s bits ⟨hr1_le, hgb1, _⟩
    refine ⟨by omega, goodBefore_mono (sc₀ n) (P n) (t + 1) r s bits hgb1, ?_⟩
    intro hr_eq
    omega
  have hcap : ∀ r < t + 1, ∀ s, Reachable (sc₀ n) r 0 initial s → active r s →
      ∀ w : (sc₀ n).grid, sampling (sc₀ n) r s w.val ≤ 1 / 2 := fun r hr s hreach hact w =>
    hcap_good (t + 1) r s hr hreach hact.2.1 w
  have hinv_le : ∀ out : State, Reachable (sc₀ n) (t + 1) 0 initial out → active (t + 1) out →
      ∀ x ∈ g2Line n pq ∩ (sc₀ n).rectangle (t + 1),
        OpenFlipWitness.IsOpen (out.raw : Set Point) x →
        1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) (t + 1) out x) ≤
          (n : ℝ) ^ (-(9 * eta0 / 10)) := by
    intro out _ hact x hx _
    have hG2 : G2 n (t + 1) out := hact.2.2 rfl
    have hx_act : x ∈ activeVertices n (t + 1) :=
      rectangle_subset_activeVertices n (t + 1) (Finset.mem_inter.mp hx).2
    have hZ := hG2 x hx_act
    have hside_eq : (sc₀ n).side = n := sc₀_side_eq n
    have hinc_le : (sc₀ n).increment (t + 1) ≤ ((sc₀ n).side : ℝ) ^ (-eta0 / 5) := by
      rw [hside_eq]
      exact certifiedSchedule_increment_le cutoff0 eta0 n (t + 1) hn_pos
    have hinv := NibbleReplayBridge.G4_inv_compensator_le (sc₀ n) (t + 1) out x
      (by rw [hside_eq]; exact hnR) eta0_pos alpha_le_one_sub_eta0 hinc_le
      (by simpa only [hside_eq] using hZ)
    simpa only [hside_eq] using hinv
  have hoverlap : ∀ U : Finset Point,
      U ⊆ g2Line n pq ∩ (sc₀ n).rectangle (t + 1) → U.card ≤ g2LineOrder →
      ∀ r < t + 1, ∀ s, Reachable (sc₀ n) r 0 initial s → active r s →
        roundOverlapCost (sc₀ n) r s ∅ U ≤ E_bound r := by
    intro U hU hUc r hr s hreach hact
    have hU_grid : U ⊆ RawNibbleTarget.grid n := fun x hx =>
      (Finset.mem_filter.mp (Finset.mem_inter.mp (hU hx)).1).1
    exact hE_ov ∅ U (Finset.empty_subset _) hU_grid (by simp) hUc r hr s hreach hact.2.1
  have hres := hmain (t + 1) active pq hpq hstep E_bound C_E hactive_mono hcap hinv_le
    hoverlap hE_sum
  have hact_target : ∀ out, active (t + 1) out ↔
      (goodBefore (sc₀ n) (P n) (t + 1) (t + 1) out ∧ G2 n (t + 1) out) := by
    intro out
    simp only [active, le_rfl, true_and]
    exact ⟨fun ⟨hg, h2⟩ => ⟨hg, h2 trivial⟩, fun ⟨hg, h2⟩ => ⟨hg, fun _ => h2⟩⟩
  simpa only [hact_target] using hres

/-- Unconditional first-failure reduction for `Comp.g2line` to `Comp.g2` plus an
explicit polynomial-decay union remainder over `g2Checks n`. -/
theorem g2line_componentMass_le_g2_add_remainder :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ n in atTop, ∀ t < R₀ n,
        componentMass compSet (compPred n) n t Comp.g2line ≤
          componentMass compSet (compPred n) n t Comp.g2 +
            ((g2Checks n).card : ℝ) * C * (n : ℝ) ^ (-25 : ℝ) := by
  obtain ⟨C, hC, hsingle⟩ := g2line_single_check_stopped_tail
  refine ⟨C, hC, ?_⟩
  filter_upwards [hsingle, certifiedSchedule_setup cutoff0 eta0,
    eventually_ge_atTop (1 : ℕ)] with n hsin hsetup hn1
  obtain ⟨_, _, hinc, hshort⟩ := hsetup
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  intro t ht
  let checks := g2Checks n
  let g2Branch : State → ℝ := fun out =>
    if GoodPrefix (sc₀ n) (P n) t out ∧ ¬ G2 n (t + 1) out then 1 else 0
  let checkBranch : (Point × Point) → State → ℝ := fun pq out =>
    if aStar0 n < stepSize pq.1 pq.2 ∧
        (goodBefore (sc₀ n) (P n) (t + 1) (t + 1) out ∧ G2 n (t + 1) out) ∧
        (n : ℝ) ^ (-(eta0 / 8)) < hittingWeight (sc₀ n) (t + 1) out (g2Line n pq)
    then 1 else 0
  have hpoint : ∀ out : State,
      (if GoodPrefix (sc₀ n) (P n) t out ∧ ¬ G2line n (t + 1) out then (1 : ℝ) else 0) ≤
        g2Branch out + ∑ pq ∈ checks, checkBranch pq out := by
    intro out
    have hg2_nn : 0 ≤ g2Branch out := by dsimp [g2Branch]; split_ifs <;> norm_num
    have hsum_nn : 0 ≤ ∑ pq ∈ checks, checkBranch pq out :=
      Finset.sum_nonneg fun pq _ => by dsimp [checkBranch]; split_ifs <;> norm_num
    by_cases hfail : GoodPrefix (sc₀ n) (P n) t out ∧ ¬ G2line n (t + 1) out
    · rw [ite_eq_left hfail]
      by_cases hG2 : G2 n (t + 1) out
      · have hnot : ∃ pq ∈ checks, aStar0 n < stepSize pq.1 pq.2 ∧
            (n : ℝ) ^ (-(eta0 / 8)) < hittingWeight (sc₀ n) (t + 1) out (g2Line n pq) := by
          have h2 := hfail.2
          unfold G2line at h2
          push Not at h2
          exact h2
        obtain ⟨pq₀, hpq₀, hst, hhw⟩ := hnot
        have hgb : goodBefore (sc₀ n) (P n) (t + 1) (t + 1) out :=
          (goodBefore_target (sc₀ n) (P n) (t + 1) out).mpr (by simpa using hfail.1)
        have hchk1 : checkBranch pq₀ out = 1 := by
          dsimp [checkBranch]
          rw [ite_eq_left ⟨hst, ⟨hgb, hG2⟩, hhw⟩]
        have hle_sum : (1 : ℝ) ≤ ∑ pq ∈ checks, checkBranch pq out := by
          rw [← hchk1]
          exact Finset.single_le_sum (f := fun pq => checkBranch pq out)
            (fun pq _ => by dsimp [checkBranch]; split_ifs <;> norm_num) hpq₀
        linarith
      · have hg2_1 : g2Branch out = 1 := by
          dsimp [g2Branch]
          rw [ite_eq_left ⟨hfail.1, hG2⟩]
        linarith
    · rw [ite_eq_right hfail]
      exact add_nonneg hg2_nn hsum_nn
  have hcomp_g2l :
      componentMass compSet (compPred n) n t Comp.g2line =
        expectationFrom (sc₀ n)
          (fun out => if GoodPrefix (sc₀ n) (P n) t out ∧ ¬ G2line n (t + 1) out
            then (1 : ℝ) else 0) (t + 1) 0 initial := rfl
  have hcomp_g2 :
      componentMass compSet (compPred n) n t Comp.g2 =
        expectationFrom (sc₀ n) g2Branch (t + 1) 0 initial := rfl
  rw [hcomp_g2l, hcomp_g2]
  have hexp_le := expectationFrom_le_of_le (sc₀ n) _ _ (t + 1) 0 initial
    (fun r _ _ => hinc r) (fun r _ _ v => hshort r v) (fun _ => zero_le_one) hpoint
  rw [SubPoissonMomentClosures.expectationFrom_add, SubPoissonMomentClosures.expectationFrom_sum] at hexp_le
  refine hexp_le.trans (add_le_add le_rfl ?_)
  have hcheck_le : ∀ pq ∈ checks,
      expectationFrom (sc₀ n) (checkBranch pq) (t + 1) 0 initial ≤ C * (n : ℝ) ^ (-25 : ℝ) := by
    intro pq hpq
    by_cases hst : aStar0 n < stepSize pq.1 pq.2
    · have hcb : checkBranch pq = (fun out =>
          if (goodBefore (sc₀ n) (P n) (t + 1) (t + 1) out ∧ G2 n (t + 1) out) ∧
              (n : ℝ) ^ (-(eta0 / 8)) < hittingWeight (sc₀ n) (t + 1) out (g2Line n pq)
          then (1 : ℝ) else 0) := by
        funext out
        dsimp [checkBranch]
        simp only [hst, true_and]
      rw [hcb]
      exact hsin t ht pq hpq hst
    · have hcb0 : checkBranch pq = fun _ => 0 := by
        funext out
        dsimp [checkBranch]
        simp [hst]
      have hexp_zero : expectationFrom (sc₀ n) (fun _ => (0 : ℝ)) (t + 1) 0 initial = 0 := by
        have h := SubPoissonMomentClosures.expectationFrom_const_mul (sc₀ n) 0
          (fun _ => (1 : ℝ)) (t + 1) 0 initial
        simpa using h
      rw [hcb0, hexp_zero]
      positivity
  calc
    ∑ pq ∈ checks, expectationFrom (sc₀ n) (checkBranch pq) (t + 1) 0 initial
      ≤ ∑ _pq ∈ checks, C * (n : ℝ) ^ (-25 : ℝ) := Finset.sum_le_sum hcheck_le
    _ = (checks.card : ℝ) * C * (n : ℝ) ^ (-25 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

/-- Unconditional first-failure reduction for `Comp.g2line` to `Comp.g4` plus the
polynomial-decay union remainder. -/
theorem g2line_componentMass_le_g4_add_remainder :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ n in atTop, ∀ t < R₀ n,
        componentMass compSet (compPred n) n t Comp.g2line ≤
          componentMass compSet (compPred n) n t Comp.g4 +
            ((g2Checks n).card : ℝ) * C * (n : ℝ) ^ (-25 : ℝ) := by
  obtain ⟨C, hC, hg2l⟩ := g2line_componentMass_le_g2_add_remainder
  refine ⟨C, hC, ?_⟩
  filter_upwards [hg2l, g2_componentMass_le_g4] with n h1 hg2 t ht
  exact (h1 t ht).trans (add_le_add (hg2 t) le_rfl)

/-- Summed `Comp.g2line` union-remainder envelope across all `R₀ n` rounds. -/
noncomputable def bG2LineRem (C : ℝ) (n : ℕ) : ℝ :=
  (R₀ n : ℝ) * ((g2Checks n).card : ℝ) * (C * (n : ℝ) ^ (-25 : ℝ))

theorem bG2LineRem_tendsto_zero (C : ℝ) (hC : 0 ≤ C) :
    Tendsto (bG2LineRem C) atTop (𝓝 0) := by
  unfold bG2LineRem R₀
  exact NibbleConcreteG2Closure.g2_certified_union_tendsto_zero C hC

theorem g2line_remainder_sum_tendsto_zero (C : ℝ) (hC : 0 ≤ C) :
    Tendsto (fun n : ℕ => ∑ _t ∈ Finset.range (R₀ n),
        ((g2Checks n).card : ℝ) * C * (n : ℝ) ^ (-25 : ℝ))
      atTop (𝓝 0) := by
  have hlim := bG2LineRem_tendsto_zero C hC
  refine hlim.congr fun n => ?_
  unfold bG2LineRem
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

end G2LineFirstFailure

section YovFirstFailure

/-- Unconditional single-pair stopped tail bound for `Comp.yov` on any distinct
pair `pq ∈ g2Checks n`, discharging both `hcap` and `hoverlap` via
`certified_general_hoverlap (2 * yovOrder)`. -/
theorem yov_single_pair_stopped_tail_le :
    ∀ᶠ n in atTop, ∀ t < R₀ n, ∀ pq ∈ g2Checks n, pq.1 ≠ pq.2 →
      expectationFrom (sc₀ n) (fun out =>
          if goodBefore (sc₀ n) (P n) (t + 1) (t + 1) out ∧
              (n : ℝ) ^ (eta0 / 2) <
                ((NibbleG4OverlapDrift.rawOverlap (sc₀ n) out pq.1 pq.2).card : ℝ)
          then (1 : ℝ) else 0) (t + 1) 0 initial ≤
        Real.exp (certifiedHoverlapCap (2 * yovOrder)) * (n : ℝ) ^ (-20 : ℝ) := by
  filter_upwards [yov_single_pair_tail_conditional_reachable,
    sampling_le_half_of_reachable_goodBefore,
    certified_general_hoverlap_explicit (2 * yovOrder)] with n htail hcap_good hOV
  intro t ht pq hpq hne
  obtain ⟨E_bound, hE_sum, hE_ov⟩ := hOV t ht
  exact htail (t + 1) (fun r s => goodBefore (sc₀ n) (P n) (t + 1) r s) pq hpq hne E_bound
    (certifiedHoverlapCap (2 * yovOrder))
    (fun r s bits hact => goodBefore_mono (sc₀ n) (P n) (t + 1) r s bits hact)
    (fun r hr s hreach hact w => hcap_good (t + 1) r s hr hreach hact w)
    (fun takeSet openSet htk hop htkc hopc r hr s hreach hact =>
      hE_ov takeSet openSet htk hop htkc hopc r hr s hreach hact)
    hE_sum

/-- Explicit unconditional first-failure union bound for `Comp.yov`. -/
noncomputable def bYov (n : ℕ) : ℝ :=
  (R₀ n : ℝ) * ((g2Checks n).card : ℝ) *
    (Real.exp (certifiedHoverlapCap (2 * yovOrder)) * (n : ℝ) ^ (-20 : ℝ))

theorem yov_componentMass_sum_le :
    ∀ᶠ n in atTop,
      (∑ t ∈ Finset.range (R₀ n), componentMass compSet (compPred n) n t Comp.yov) ≤
        bYov n := by
  filter_upwards [yov_single_pair_stopped_tail_le, certifiedSchedule_setup cutoff0 eta0,
    eventually_ge_atTop (1 : ℕ)] with n hpairs hsetup hn1
  obtain ⟨_, _, hinc, hshort⟩ := hsetup
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  let Q (pq : Point × Point) (_q : ℕ) (s : State) : Prop :=
    pq.1 ≠ pq.2 →
      ((NibbleG4OverlapDrift.rawOverlap (sc₀ n) s pq.1 pq.2).card : ℝ) ≤
        (n : ℝ) ^ (eta0 / 2)
  have hround : ∀ t ∈ Finset.range (R₀ n),
      componentMass compSet (compPred n) n t Comp.yov ≤
        ((g2Checks n).card : ℝ) *
          (Real.exp (certifiedHoverlapCap (2 * yovOrder)) * (n : ℝ) ^ (-20 : ℝ)) := by
    intro t ht
    have htR : t < R₀ n := Finset.mem_range.mp ht
    have hcomp_eq : componentMass compSet (compPred n) n t Comp.yov =
        stoppedFailureMass (sc₀ n) (P n) (Yov n) t := by
      unfold componentMass P compPred
      rfl
    rw [hcomp_eq]
    have hYov_eq : Yov n = fun q s => ∀ pq ∈ g2Checks n, Q pq q s := rfl
    rw [hYov_eq]
    refine (stoppedFailureMass_le_finset (g2Checks n) (P n) Q (sc₀ n) t hinc hshort).trans ?_
    have hterm : ∀ pq ∈ g2Checks n,
        stoppedFailureMass (sc₀ n) (P n) (Q pq) t ≤
          Real.exp (certifiedHoverlapCap (2 * yovOrder)) * (n : ℝ) ^ (-20 : ℝ) := by
      intro pq hpq
      by_cases hne : pq.1 ≠ pq.2
      · refine le_trans ?_ (hpairs t htR pq hpq hne)
        unfold stoppedFailureMass
        apply expectationFrom_le_of_reachable (sc₀ n) _ _ (t + 1) 0 initial
          (fun j _ _ => hinc j) (fun j _ _ => hshort j) (fun _ => zero_le_one)
        intro out _
        by_cases h : GoodPrefix (sc₀ n) (P n) t out ∧ ¬ Q pq (t + 1) out
        · have hg : goodBefore (sc₀ n) (P n) (t + 1) (t + 1) out :=
            (goodBefore_target (sc₀ n) (P n) (t + 1) out).mpr (by simpa using h.1)
          have hlt : (n : ℝ) ^ (eta0 / 2) <
              ((NibbleG4OverlapDrift.rawOverlap (sc₀ n) out pq.1 pq.2).card : ℝ) := by
            have h2 := h.2
            dsimp [Q] at h2
            push Not at h2
            exact h2.2
          rw [ite_eq_left h, ite_eq_left ⟨hg, hlt⟩]
        · rw [ite_eq_right h]
          split_ifs <;> norm_num
      · have hzero : stoppedFailureMass (sc₀ n) (P n) (Q pq) t ≤ 0 := by
          unfold stoppedFailureMass
          have hexp_zero : expectationFrom (sc₀ n) (fun _ => (0 : ℝ)) (t + 1) 0 initial = 0 := by
            have h := SubPoissonMomentClosures.expectationFrom_const_mul (sc₀ n) 0
              (fun _ => (1 : ℝ)) (t + 1) 0 initial
            simpa using h
          refine le_trans ?_ hexp_zero.le
          apply expectationFrom_le_of_reachable (sc₀ n) _ _ (t + 1) 0 initial
            (fun j _ _ => hinc j) (fun j _ _ => hshort j) (fun _ => zero_le_one)
          intro out _
          have hq : Q pq (t + 1) out := fun hc => absurd hc hne
          simp [hq]
        exact hzero.trans (by positivity)
    calc
      ∑ pq ∈ g2Checks n, stoppedFailureMass (sc₀ n) (P n) (Q pq) t
        ≤ ∑ _pq ∈ g2Checks n,
            Real.exp (certifiedHoverlapCap (2 * yovOrder)) * (n : ℝ) ^ (-20 : ℝ) :=
          Finset.sum_le_sum hterm
      _ = ((g2Checks n).card : ℝ) *
            (Real.exp (certifiedHoverlapCap (2 * yovOrder)) * (n : ℝ) ^ (-20 : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  calc
    ∑ t ∈ Finset.range (R₀ n), componentMass compSet (compPred n) n t Comp.yov
      ≤ ∑ _t ∈ Finset.range (R₀ n), ((g2Checks n).card : ℝ) *
          (Real.exp (certifiedHoverlapCap (2 * yovOrder)) * (n : ℝ) ^ (-20 : ℝ)) :=
        Finset.sum_le_sum hround
    _ = bYov n := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, bYov, mul_assoc]

theorem bYov_tendsto_zero : Tendsto bYov atTop (𝓝 0) := by
  let C : ℝ := Real.exp (certifiedHoverlapCap (2 * yovOrder))
  have hC : 0 ≤ C := Real.exp_nonneg _
  have hlim := certified_round_budget_tendsto_zero (η := eta0) (C := C) (b := (16 : ℝ))
    eta0_pos hC (by norm_num [eta0])
    (fun n _ => ((g2Checks n).card : ℝ) * (C * (n : ℝ) ^ (-20 : ℝ)))
    (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
    (Eventually.of_forall fun n _ _ => by positivity)
    (by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1 t _
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hcard : ((g2Checks n).card : ℝ) = (n : ℝ) ^ (4 : ℝ) := by
        rw [g2Checks_card_eq]
        push_cast
        rw [← Real.rpow_natCast]
        norm_num
      simp only [add_zero]
      rw [hcard]
      calc
        (n : ℝ) ^ (4 : ℝ) * (C * (n : ℝ) ^ (-20 : ℝ))
          = C * ((n : ℝ) ^ (4 : ℝ) * (n : ℝ) ^ (-20 : ℝ)) := by ring
        _ ≤ C * (n : ℝ) ^ (-16 : ℝ) := by
            rw [← Real.rpow_add hn_pos]
            norm_num)
  refine hlim.congr' ?_
  filter_upwards with n
  simp only [add_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  unfold bYov
  dsimp [C]
  ring

end YovFirstFailure

end NibbleCertifiedActiveCountClosure

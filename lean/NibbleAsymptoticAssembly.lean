import NibbleMainTheorem

/-! The final limit passage of §4.6. The three probabilistic estimates
are supplied as eventual hypotheses and are tracked in FORMALIZATION.md. -/

open RawNibbleProcess RawNibbleLaw
open Filter
open scoped Topology

namespace NibbleAsymptoticAssembly

open scoped Classical in
theorem eventually_target_of_estimates
    (sc : ℕ → Schedule) (rounds : ℕ → ℕ) (good : ℕ → State → Prop)
    (pBad δraw δdelete : ℕ → ℝ)
    (hBadLimit : Tendsto pBad atTop (𝓝 0))
    (hRawLimit : Tendsto δraw atTop (𝓝 0))
    (hDeleteLimit : Tendsto δdelete atTop (𝓝 0))
    (hSetup : ∀ᶠ n in atTop,
      (sc n).side = n ∧ (sc n).grid = RawNibbleTarget.grid n ∧
      (∀ t, 0 ≤ (sc n).increment t) ∧ (∀ t v, 0 ≤ (sc n).shortSurvival t v))
    (hSurvive : ∀ᶠ n in atTop, 1 - pBad n ≤
      expectationFrom (sc n) (fun s => if good n s then (1 : ℝ) else 0) (rounds n) 0 initial)
    (hRaw : ∀ᶠ n in atTop, ∀ out : State, good n out →
      (1 - δraw n) * (144193 / 96000 : ℝ) * n ≤ (out.raw.card : ℝ))
    (hDelete : ∀ᶠ n in atTop, expectationFrom (sc n)
      (fun out => if good n out then ((out.raw \ retained out).card : ℝ) else 0)
      (rounds n) 0 initial ≤ δdelete n * n) :
    ∀ᶠ n in atTop, GridDensityTarget.target n := by
  have hp : ∀ᶠ n in atTop, pBad n < 1 / 2 :=
    (hBadLimit.eventually_le_const (show (0 : ℝ) < 1 / 4 by norm_num)).mono fun _ h => by linarith
  have hraw : ∀ᶠ n in atTop, δraw n ≤ 49 / 288386 :=
    hRawLimit.eventually_le_const (show (0 : ℝ) < 49 / 288386 by norm_num)
  have hdel : ∀ᶠ n in atTop, δdelete n ≤ 49 / 768000 :=
    hDeleteLimit.eventually_le_const (show (0 : ℝ) < 49 / 768000 by norm_num)
  filter_upwards [hSetup, hSurvive, hRaw, hDelete, hp, hraw, hdel, eventually_gt_atTop (0 : ℕ)] with
    n hn hs hrr hdd hnP hnR hnD hnPos
  obtain ⟨hside, hgrid, hinc, hshort⟩ := hn
  have hmargin : δraw n * (144193 / 96000 : ℝ) + 49 / 192000 ≤ 49 / 96000 := by
    linarith
  have hprob : pBad n + δdelete n / (49 / 192000 : ℝ) < 1 := by
    have hquarter : δdelete n / (49 / 192000 : ℝ) ≤ 1 / 4 :=
      (div_le_iff₀ (by norm_num)).mpr (by linarith)
    linarith
  have h := NibbleMainTheorem.grid_target_of_nibble_estimates (sc n) (rounds n)
    (good n) (pBad n) (δraw n) (δdelete n) (49 / 192000)
    (by simpa only [hside] using hgrid) hinc hshort (by rwa [hside]) hs (by rwa [hside])
    (by rwa [hside]) (by norm_num) hmargin hprob
  simpa only [hside] using h

end NibbleAsymptoticAssembly

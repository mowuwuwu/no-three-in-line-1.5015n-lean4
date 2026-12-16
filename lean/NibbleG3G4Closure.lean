import NibbleG1G2Closure

/-! Concrete `(G3)` / `(G4)` / Prop 4.4 closures:
1. `sMed_shell_exponential_le`: combines `NibbleMedFirstHitLoad.sMed_load_tail_le_of_G3`
   with `NibbleConcreteInstantiation.med_shell_sum_le` to bound the medium-direction
   first-hit supermartingale exponent by a radial shell sum `∑ a ∈ Ioc cutoff aStar, 4 a * ...`.
2. `freedman_log_cube_tail_le`: combines `NibbleMartingaleAssembly.nibble_martingale_deviation_le`
   with `NibbleGammaSystem.eventually_exp_neg_log_cube_le` so any Lemma 4.0 martingale
   (Prop 4.4 Steps 1–2, Prop 4.5 `G3`, Prop 4.2 `H*`/`Y`, §4.6 `N_q`) with variance ratio
   `min (threshold'^2 / V) (threshold' / M) ≥ κ * (log n)^3` achieves `≤ O(n^(-A))`. -/

open GridLineSupports RawNibbleProcess RawNibbleLaw
open NibbleClockWeights NibbleConcreteInstantiation NibbleGammaSystem
open NibbleMedFirstHitLoad NibbleMedDirectionBudget NibbleMartingaleAssembly
open NibbleGammaEventOne NibbleMedSupermartingale NibbleMedInputs
open Filter
open scoped BigOperators Topology Classical

namespace NibbleG3G4Closure

section Prop44MediumShell

/-- For any `aStar ≥ cutoff` and uniform shell cap `shellCap r a` dominating
`(exp (θ * futureLoad) - 1) * g3HitCap` on `directionSize d = a`, the medium-direction
first-hit tail in `sMed_load_tail_le_of_G3` is bounded by `exp(-(θ * threshold) + ∑ r ∑ a, 4a * shellCap r a)`. -/
theorem sMed_shell_tail_le (plan : Plan) (q cutoff aStar : ℕ) (v : Point)
    (active : ℕ → State → Prop) (k floor : ℕ → ℝ) (shellCap : ℕ → ℕ → ℝ)
    (θ threshold : ℝ)
    (hinc : ∀ r, 0 ≤ plan.increment r) (hθ : 0 ≤ θ)
    (hk : ∀ r, 0 ≤ k r) (hf : ∀ r, 0 ≤ floor r)
    (hactive : ∀ r s bits, active (r + 1) (transition (schedule plan) r s bits) → active r s)
    (hG3 : ∀ r < q, ∀ s, Reachable (schedule plan) r 0 initial s → active r s →
      ∀ d ∈ (shortDirections aStar).filter (fun d => cutoff < directionSize d),
        (lineVertices plan.grid v d ∩ s.raw).card ≤ 1 →
        hittingWeight (schedule plan) r s (lineVertices plan.grid v d) ≤
          k r * ((lineVertices (plan.grid ∩ plan.rectangle r) v d).card : ℝ) / plan.side + floor r)
    (hcut : plan.cutoff = cutoff)
    (hshell_nn : ∀ r ∈ Finset.range q, ∀ a ∈ Finset.Ioc cutoff aStar, 0 ≤ shellCap r a)
    (hshell : ∀ r ∈ Finset.range q,
      ∀ d ∈ (shortDirections aStar).filter (fun d => cutoff < directionSize d),
        (Real.exp (θ * futureLoad plan q r v d) - 1) * g3HitCap plan v k floor r d ≤
          shellCap r (directionSize d)) :
    let D := (shortDirections aStar).filter (fun d => cutoff < directionSize d)
    expectationFrom (schedule plan) (fun out =>
      if active q out ∧ threshold ≤ ∑ d ∈ D, singleHitLoad plan q v d out
      then (1 : ℝ) else 0) q 0 initial ≤
    Real.exp (-(θ * threshold) + ∑ r ∈ Finset.range q, ∑ a ∈ Finset.Ioc cutoff aStar,
      4 * (a : ℝ) * shellCap r a) := by
  intro D
  have hG3' : ∀ r < q, ∀ s, Reachable (schedule plan) r 0 initial s → active r s →
      ∀ d ∈ (shortDirections aStar).filter (fun d => plan.cutoff < directionSize d),
        (lineVertices plan.grid v d ∩ s.raw).card ≤ 1 →
        hittingWeight (schedule plan) r s (lineVertices plan.grid v d) ≤
          k r * ((lineVertices (plan.grid ∩ plan.rectangle r) v d).card : ℝ) / plan.side + floor r := by
    simpa only [hcut] using hG3
  have hbase := sMed_load_tail_le_of_G3 plan q aStar v active k floor θ threshold
    hinc hθ hk hf hactive hG3'
  have hD_eq : (shortDirections aStar).filter (fun d => plan.cutoff < directionSize d) = D := by
    simp only [D, hcut]
  rw [hD_eq] at hbase
  refine hbase.trans (Real.exp_le_exp.mpr (add_le_add le_rfl ?_))
  refine Finset.sum_le_sum fun r hr => ?_
  calc
    ∑ d ∈ D, (Real.exp (θ * futureLoad plan q r v d) - 1) * g3HitCap plan v k floor r d
        ≤ ∑ d ∈ D, shellCap r (directionSize d) :=
          Finset.sum_le_sum fun d hd => hshell r hr d hd
    _ ≤ ∑ a ∈ Finset.Ioc cutoff aStar, 4 * (a : ℝ) * shellCap r a :=
          med_shell_sum_le aStar cutoff (shellCap r) (hshell_nn r hr)

end Prop44MediumShell

section FreedmanAsymptoticTemplate

/-- Any Lemma 4.0 martingale (`nibble_martingale_deviation_le`) whose effective
variance ratio `min (threshold'^2 / V) (threshold' / M)` is at least `4 * κ * (log n)^3`
has Freedman tail `2 * exp(...) ≤ 2 * n^(-A)` eventually. -/
theorem eventually_freedman_log_cube_tail_le {κ A : ℝ} (hκ : 0 < κ) (hA : 0 ≤ A)
    (M V threshold' : ℕ → ℝ)
    (hratio : ∀ᶠ n : ℕ in atTop,
      4 * κ * (Real.log (n : ℝ)) ^ 3 ≤
        min ((threshold' n) ^ 2 / V n) (threshold' n / M n)) :
    ∀ᶠ n : ℕ in atTop,
      2 * Real.exp (-(min ((threshold' n) ^ 2 / V n) (threshold' n / M n)) / 4) ≤
        2 * (n : ℝ) ^ (-A) := by
  have hexp := eventually_exp_neg_log_cube_le hκ hA
  filter_upwards [hratio, hexp] with n hr he
  have hle : -(min ((threshold' n) ^ 2 / V n) (threshold' n / M n)) / 4 ≤
      -κ * (Real.log (n : ℝ)) ^ 3 := by
    linarith
  exact mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr hle).trans he) (by norm_num)

end FreedmanAsymptoticTemplate

end NibbleG3G4Closure

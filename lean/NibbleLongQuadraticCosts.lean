import NibbleGammaSystem
import PrefixQuadraticCost

open GridLineSupports RawNibbleProcess NibbleGammaSystem GammaMinusOneTail
open BernoulliDoobExposure PrefixBernoulli PrefixQuadraticCost
open scoped BigOperators

namespace NibbleLongQuadraticCosts

/-- The non-collinear G4 cost after conditioning on a revealed prefix,
using the same matrix as the round tail. -/
theorem conditional_event6_le_selected (sc : Schedule) (t : ℕ) (st : State) (A : ℕ)
    (v z : Point) (rect : Finset Point) (revealed selected : Finset sc.grid) (a : sc.grid → Bool)
    (good : (sc.grid → Bool) → Prop) [DecidablePred good]
    (hinc : 0 ≤ sc.increment t) (hshort : ∀ w, 0 ≤ sc.shortSurvival t w)
    (hlong : ∀ w, 0 ≤ st.longSurvival w)
    (hsel : ∀ i ∈ revealed, a i = true → i ∈ selected) :
    let p := roundProbs sc t st
    let mat := event6Matrix sc t st A v z rect
    let picked : sc.grid → ℝ := fun i => if i ∈ selected then 1 else 0
    expectation p revealed a (fun y => if good y then quadScore mat y else 0) ≤
      quadratic mat picked +
        (∑ i, ∑ j, mat i j * (picked i * p j + p i * picked j)) + quadratic mat p := by
  intro p mat picked
  have hp := roundProbs_nonneg sc t st hinc hshort hlong
  have hp1 := roundProbs_le_one sc t st
  have hmat := event6Matrix_nonneg sc t st A v z rect hshort hlong
  have hq (y : sc.grid → Bool) : quadScore mat y = quadratic mat (fun i => bit (y i)) := by
    simp only [quadScore, quadratic, mul_assoc]
  have hmono : expectation p revealed a (fun y => if good y then quadScore mat y else 0) ≤
      expectation p revealed a (fun y => quadratic mat (fun i => bit (y i))) := by
    unfold expectation
    refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (kernel_nonneg p revealed a y hp hp1)
    change (if good y then quadScore mat y else 0) ≤ quadratic mat (fun i => bit (y i))
    rw [← hq]
    split
    · exact le_rfl
    · exact quadScore_nonneg mat hmat y
  exact (hmono.trans (expectation_quadratic_le_of_selected p revealed selected a mat
    (event6Matrix_diag sc t st A v z rect) hmat hp hsel)).trans_eq (quadratic_add_input mat picked p)

set_option maxHeartbeats 600000 in
/-- For any prefix of a realization, the selected-selected contribution is
bounded by the terminal round score. Only the mixed contributions use the
number of selected bits. -/
theorem conditional_event6_le_terminal (sc : Schedule) (t : ℕ) (st : State) (A : ℕ)
    (v z : Point) (rect : Finset Point) (revealed : Finset sc.grid) (a bits : sc.grid → Bool)
    (good : (sc.grid → Bool) → Prop) [DecidablePred good] (R C E : ℝ)
    (hinc : 0 ≤ sc.increment t) (hshort : ∀ w, 0 ≤ sc.shortSurvival t w)
    (hlong : ∀ w, 0 ≤ st.longSurvival w) (ha : ∀ i ∈ revealed, a i = bits i)
    (hR : ∀ i, (∑ j, roundProbs sc t st j * event6Matrix sc t st A v z rect i j) ≤ R)
    (hC : ∀ j, (∑ i, roundProbs sc t st i * event6Matrix sc t st A v z rect i j) ≤ C)
    (hE : quadratic (event6Matrix sc t st A v z rect) (roundProbs sc t st) ≤ E) :
    let selected := Finset.univ.filter (fun i => bits i = true)
    let mat := event6Matrix sc t st A v z rect
    expectation (roundProbs sc t st) revealed a (fun y => if good y then quadScore mat y else 0) ≤
      quadScore mat bits + (selected.card : ℝ) * (R + C) + E := by
  intro selected mat
  let p := roundProbs sc t st
  let picked : sc.grid → ℝ := fun i => if i ∈ selected then 1 else 0
  have hsel (i : sc.grid) (hi : i ∈ revealed) (hb : a i = true) : i ∈ selected := by
    simp [selected, ← ha i hi, hb]
  have hbit (i : sc.grid) : picked i = bit (bits i) := by
    cases hb : bits i <;> simp [picked, selected, bit, hb]
  have hterminal : quadratic mat picked = quadScore mat bits := by
    simp only [quadratic, quadScore, hbit, mul_assoc]
  calc
    _ ≤ quadratic mat picked + (∑ i, ∑ j, mat i j * (picked i * p j + p i * picked j)) + quadratic mat p :=
      conditional_event6_le_selected sc t st A v z rect revealed selected a good hinc hshort hlong hsel
    _ ≤ _ := by
      rw [hterminal]
      exact add_le_add (add_le_add (le_refl _) (mixed_selected_le mat p selected R C hR hC)) hE

end NibbleLongQuadraticCosts

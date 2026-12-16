import CertificateScheduleSetup
import NibbleGammaPairBounds
import NibbleMedDirectionBudget
import NibbleMedFirstHitLoad
import NibbleMartingaleAssembly

/-! Concrete instantiation of the certified M96 rectangular schedule
(`CertificateScheduleSetup.certifiedSchedule`) into `NibbleRectanglePlan`,
`NibbleMedDirectionBudget`, `NibbleMedFirstHitLoad`, and
`NibbleMartingaleAssembly.nibble_eventually_target_of_round_budgets`. -/

open GridLineSupports RawNibbleProcess RawNibbleLaw
open NibbleClockWeights NibblePlanSubdivision NibblePlanBounds NibbleRectanglePlan
open CertificateLeafPartition CertificateRectangleSchedule CertificateScheduleSetup
open NibbleGammaSystem NibbleGammaPairBounds NibbleMedDirectionBudget
open NibbleMedFirstHitLoad NibbleMartingaleAssembly
open Filter
open scoped BigOperators Topology Classical

namespace NibbleConcreteInstantiation

section CertifiedScheduleProperties

noncomputable def certifiedStages : List RectangleStage :=
  stages fullLeaves

noncomputable def certifiedRounds (η : ℝ) (n : ℕ) : ℕ :=
  (subdividedStages (certifiedStages.map (latticeStage n)) η n).length

theorem certifiedStages_density_nonneg : ∀ r ∈ certifiedStages, 0 ≤ r.density :=
  stages_density_nonneg fullLeaves

theorem certifiedSchedule_setup (cutoff : ℕ) (η : ℝ) :
    ∀ᶠ n in atTop,
      (certifiedSchedule cutoff η n).side = n ∧
      (certifiedSchedule cutoff η n).grid = RawNibbleTarget.grid n ∧
      (∀ t, 0 ≤ (certifiedSchedule cutoff η n).increment t) ∧
      (∀ t v, 0 ≤ (certifiedSchedule cutoff η n).shortSurvival t v) := by
  simpa only [certifiedSchedule, certifiedStages] using
    rectangleSchedule_setup certifiedStages cutoff η certifiedStages_density_nonneg

theorem certifiedSchedule_increment_le (cutoff : ℕ) (η : ℝ) (n t : ℕ) (hn : 0 < n) :
    (certifiedSchedule cutoff η n).increment t ≤ (n : ℝ) ^ (-η / 5) :=
  rectangleSchedule_increment_le certifiedStages cutoff η n t hn

theorem certifiedSchedule_eventually_increment_lower (cutoff : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ t < certifiedRounds η n,
      1 / (2 * (n : ℝ) ^ (η / 5)) ≤ (certifiedSchedule cutoff η n).increment t :=
  rectangleSchedule_eventually_increment_lower certifiedStages cutoff hη

theorem certifiedSchedule_round_count_le (η : ℝ) (n : ℕ) :
    (certifiedRounds η n : ℝ) ≤
      (n : ℝ) ^ (η / 5) * (certifiedStages.map RectangleStage.density).sum + certifiedStages.length :=
  rectangleSchedule_round_count_le certifiedStages η n certifiedStages_density_nonneg

end CertifiedScheduleProperties

section MediumShellBound

/-- Shell-summed medium-direction (`cutoff < directionSize d ≤ aStar`) bound for any
radially monotone upper bound `f (directionSize d)`. -/
theorem med_shell_sum_le (aStar cutoff : ℕ) (f : ℕ → ℝ)
    (hf : ∀ a ∈ Finset.Ioc cutoff aStar, 0 ≤ f a) :
    (∑ d ∈ (shortDirections aStar).filter (fun d => cutoff < directionSize d),
        f (directionSize d)) ≤
      ∑ a ∈ Finset.Ioc cutoff aStar, 4 * (a : ℝ) * f a := by
  let D := (shortDirections aStar).filter (fun d => cutoff < directionSize d)
  have hpart : ∀ a ∈ Finset.Ioc cutoff aStar,
      (D.filter (fun d => directionSize d = a)).card ≤ 4 * a := by
    intro a ha
    have ha_pos : 0 < a := lt_of_le_of_lt (Nat.zero_le cutoff) (Finset.mem_Ioc.mp ha).1
    have hsub : D.filter (fun d => directionSize d = a) ⊆
        (shortDirections aStar).filter (fun d => directionSize d = a) := by
      intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hdD, hda⟩
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hdD).1, hda⟩
    exact (Finset.card_le_card hsub).trans (shortDirections_shell_card_le aStar a ha_pos)
  calc
    ∑ d ∈ D, f (directionSize d)
        = ∑ a ∈ Finset.Ioc cutoff aStar,
            ∑ d ∈ D.filter (fun d => directionSize d = a), f (directionSize d) := by
          symm
          refine Finset.sum_fiberwise_of_maps_to ?_ _
          intro d hd
          rcases Finset.mem_filter.mp hd with ⟨hdA, hdC⟩
          have hle : directionSize d ≤ aStar := (mem_shortDirections_iff.mp hdA).1
          exact Finset.mem_Ioc.mpr ⟨hdC, hle⟩
    _ = ∑ a ∈ Finset.Ioc cutoff aStar,
          ((D.filter (fun d => directionSize d = a)).card : ℝ) * f a := by
          refine Finset.sum_congr rfl fun a _ => ?_
          have hcon : ∑ d ∈ D.filter (fun d => directionSize d = a), f (directionSize d) =
              ∑ _d ∈ D.filter (fun d => directionSize d = a), f a := by
            refine Finset.sum_congr rfl fun d hd => ?_
            rw [(Finset.mem_filter.mp hd).2]
          rw [hcon, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ a ∈ Finset.Ioc cutoff aStar, 4 * (a : ℝ) * f a := by
          refine Finset.sum_le_sum fun a ha => ?_
          have hcardR : ((D.filter (fun d => directionSize d = a)).card : ℝ) ≤ 4 * (a : ℝ) := by
            exact_mod_cast hpart a ha
          exact mul_le_mul_of_nonneg_right hcardR (hf a ha)

end MediumShellBound

section CertifiedMainAssembly

/-- Concrete `CertificateScheduleSetup.certifiedSchedule` wrapper around
`NibbleMartingaleAssembly.nibble_eventually_target_of_round_budgets`.
Once concrete `(n, η, cutoff)` budgets `ε1..ε4`, `δraw`, and `stepCap` are supplied,
this yields `∀ᶠ n in atTop, GridDensityTarget.target n` unconditionally. -/
theorem certified_eventually_target_of_budgets
    (cutoff : ℕ) (η : ℝ)
    (G1 G2 G3 G4 : ℕ → ℕ → State → Prop)
    (ε1 ε2 ε3 ε4 stepCap : ℕ → ℕ → ℝ)
    (δraw : ℕ → ℝ)
    (hBadLimit : Tendsto (fun n => ∑ t ∈ Finset.range (certifiedRounds η n),
        (ε1 n t + ε2 n t + ε3 n t + ε4 n t)) atTop (𝓝 0))
    (hRawLimit : Tendsto δraw atTop (𝓝 0))
    (hDeleteLimit : Tendsto (fun n => (∑ t ∈ Finset.range (certifiedRounds η n), stepCap n t) / n)
        atTop (𝓝 0))
    (hBudgets : ∀ᶠ n in atTop,
      (∀ t, 0 ≤ ε1 n t) ∧ (∀ t, 0 ≤ ε2 n t) ∧
      (∀ t, 0 ≤ ε3 n t) ∧ (∀ t, 0 ≤ ε4 n t) ∧ (∀ t, 0 ≤ stepCap n t) ∧
      (G1 n 0 initial ∧ G2 n 0 initial ∧ G3 n 0 initial ∧ G4 n 0 initial) ∧
      (∀ t s bits,
        (G1 n (t + 1) (transition (certifiedSchedule cutoff η n) t s bits) ∧
         G2 n (t + 1) (transition (certifiedSchedule cutoff η n) t s bits) ∧
         G3 n (t + 1) (transition (certifiedSchedule cutoff η n) t s bits) ∧
         G4 n (t + 1) (transition (certifiedSchedule cutoff η n) t s bits)) →
        (G1 n t s ∧ G2 n t s ∧ G3 n t s ∧ G4 n t s)) ∧
      (∀ t < certifiedRounds η n, ∀ s, Reachable (certifiedSchedule cutoff η n) t 0 initial s →
        (G1 n t s ∧ G2 n t s ∧ G3 n t s ∧ G4 n t s) →
        (∑ bits : (certifiedSchedule cutoff η n).grid → Bool,
          roundLaw (certifiedSchedule cutoff η n) t s bits *
            (if G1 n (t + 1) (transition (certifiedSchedule cutoff η n) t s bits)
             then (0 : ℝ) else 1)) ≤ ε1 n t) ∧
      (∀ t < certifiedRounds η n, ∀ s, Reachable (certifiedSchedule cutoff η n) t 0 initial s →
        (G1 n t s ∧ G2 n t s ∧ G3 n t s ∧ G4 n t s) →
        (∑ bits : (certifiedSchedule cutoff η n).grid → Bool,
          roundLaw (certifiedSchedule cutoff η n) t s bits *
            (if G2 n (t + 1) (transition (certifiedSchedule cutoff η n) t s bits)
             then (0 : ℝ) else 1)) ≤ ε2 n t) ∧
      (∀ t < certifiedRounds η n, ∀ s, Reachable (certifiedSchedule cutoff η n) t 0 initial s →
        (G1 n t s ∧ G2 n t s ∧ G3 n t s ∧ G4 n t s) →
        (∑ bits : (certifiedSchedule cutoff η n).grid → Bool,
          roundLaw (certifiedSchedule cutoff η n) t s bits *
            (if G3 n (t + 1) (transition (certifiedSchedule cutoff η n) t s bits)
             then (0 : ℝ) else 1)) ≤ ε3 n t) ∧
      (∀ t < certifiedRounds η n, ∀ s, Reachable (certifiedSchedule cutoff η n) t 0 initial s →
        (G1 n t s ∧ G2 n t s ∧ G3 n t s ∧ G4 n t s) →
        (∑ bits : (certifiedSchedule cutoff η n).grid → Bool,
          roundLaw (certifiedSchedule cutoff η n) t s bits *
            (if G4 n (t + 1) (transition (certifiedSchedule cutoff η n) t s bits)
             then (0 : ℝ) else 1)) ≤ ε4 n t))
    (hRaw : ∀ᶠ n in atTop, ∀ out : State,
      (G1 n (certifiedRounds η n) out ∧ G2 n (certifiedRounds η n) out ∧
       G3 n (certifiedRounds η n) out ∧ G4 n (certifiedRounds η n) out) →
      (1 - δraw n) * (144193 / 96000 : ℝ) * n ≤ (out.raw.card : ℝ))
    (hDelStep : ∀ᶠ n in atTop, ∀ t s, Reachable (certifiedSchedule cutoff η n) t 0 initial s →
      (G1 n t s ∧ G2 n t s ∧ G3 n t s ∧ G4 n t s) →
      (∑ bits : (certifiedSchedule cutoff η n).grid → Bool,
        roundLaw (certifiedSchedule cutoff η n) t s bits *
          (((transition (certifiedSchedule cutoff η n) t s bits).raw \
            retained (transition (certifiedSchedule cutoff η n) t s bits)).card : ℝ)) ≤
        ((s.raw \ retained s).card : ℝ) + stepCap n t) :
    ∀ᶠ n in atTop, GridDensityTarget.target n :=
  nibble_eventually_target_of_round_budgets (certifiedSchedule cutoff η) (certifiedRounds η)
    G1 G2 G3 G4 ε1 ε2 ε3 ε4 stepCap δraw
    hBadLimit hRawLimit hDeleteLimit (certifiedSchedule_setup cutoff η)
    hBudgets hRaw hDelStep

end CertifiedMainAssembly

end NibbleConcreteInstantiation

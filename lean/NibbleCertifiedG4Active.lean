import NibbleCertifiedG4Closure

open GridLineSupports RawNibbleProcess Filter
open CertificateScheduleSetup NibbleConcreteInstantiation NibbleConcreteG1G2G3G4Defs
open NibbleCertifiedDiscreteRadon NibbleCertifiedG4Closure NibbleAsymptoticRates
open scoped BigOperators Classical Topology

namespace NibbleCertifiedG4Active

attribute [local irreducible] certifiedSchedule

noncomputable def mediumExposureBound (n : ℕ) (floorBound : ℝ) : ℝ :=
  let K := 1 + eta0 / 100
  K * (K * (K * ((249 / 250 : ℝ) * Real.log ((aStar0 n : ℝ) / cutoff0) + radonConstError) +
    floorBound) + eta0 / 25 * Real.log (n : ℝ)) + floorBound

noncomputable def longExposureBound (n : ℕ) : ℝ :=
  (249 / 250 : ℝ) * Real.log ((n : ℝ) / aStar0 n) + radonConstError + eta0 / 100 * Real.log (n : ℝ)

/-- The preceding compensator lower bounds control the sampling cap. Actual
short survival and the numerical exponent budget then reduce the current
lower bound to the two accumulated exposures along the realized history. -/
theorem eventually_certified_compensator_lower {floorBound : ℝ} (hf : 0 ≤ floorBound) :
    ∀ᶠ n : ℕ in atTop,
      let sc := certifiedSchedule cutoff0 eta0 n
      ∀ (q : ℕ) (bits : ℕ → Point → Bool) (v : Point),
        (∀ j < q, ∀ w ∈ candidates sc j (run sc bits j),
          (n : ℝ) ^ (-((249 : ℝ) / 250) - eta0 / 10) ≤ compensator sc j (run sc bits j) w) →
        (∑ j ∈ Finset.range q, ∑ w ∈ medBlockers sc j (run sc bits j) (aStar0 n) v,
          sampling sc j (run sc bits j) w) ≤ mediumExposureBound n floorBound →
        (∑ j ∈ Finset.range q, ∑ w ∈ longLongBlockers sc j (run sc bits j) (aStar0 n) v,
          sampling sc j (run sc bits j) w) ≤ longExposureBound n →
        (n : ℝ) ^ (-((249 : ℝ) / 250) - eta0 / 10) ≤ compensator sc q (run sc bits q) v := by
  obtain ⟨c, hc, hc1, hShort⟩ := NibbleShortSurvivalClosure.eventually_certifiedSchedule_shortSurvival_lower
  have hBudget := eventually_compensator_exponent_budget hf hc hc1
  have hCapSmall := (tendsto_natCast_rpow_neg_atTop (show 0 < 11 * eta0 / 10 by norm_num [eta0])).eventually_le_const
    (show (0 : ℝ) < 1 / 2 by norm_num)
  filter_upwards [certifiedSchedule_setup cutoff0 eta0, eventually_ge_atTop (1 : ℕ),
    hShort, hBudget, hCapSmall] with n hs hn hshort hbudget hcapSmall
  intro sc q bits v hPrev hmed hlong
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hcap : ∀ j < q, ∀ w ∈ longBlockers sc j (run sc bits j) v,
      sampling sc j (run sc bits j) w ≤ (n : ℝ) ^ (-(11 * eta0 / 10)) := by
    intro j hj w hw
    unfold longBlockers at hw
    have hwC := (Finset.mem_filter.mp hw).1
    exact (certified_sampling_eq_ratio n j (run sc bits j) w hnR hwC (hPrev j hj w hwC)).2
  exact compensator_lower_of_med_and_long_bounds sc hn q bits (v := v)
    (MT := mediumExposureBound n floorBound) (LT := longExposureBound n)
    (fun j _ => hs.2.2.1 j) (fun j _ => hs.2.2.2 j) hc (hshort q v) hcap hcapSmall hmed hlong hbudget

end NibbleCertifiedG4Active

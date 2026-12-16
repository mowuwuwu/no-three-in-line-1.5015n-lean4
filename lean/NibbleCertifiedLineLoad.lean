import CertificateActualChord
import CertificateScheduleSetup
import NibbleMedDirectionBudget
import Mathlib.Data.List.Nodup

/-! The full certified schedule inherits the table density bound at each
vertex, giving the required discrete primitive-line load bound. -/

open GridLineSupports NibbleClockWeights NibblePlanBounds NibbleRectanglePlan
open CertificateLeafCover CertificateLeafPartition CertificateRectangleSchedule CertificateScheduleSetup
open scoped BigOperators Classical

namespace NibbleCertifiedLineLoad

private theorem piecesOf_nodup (leaf : Leaf) : (piecesOf leaf).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro i _
    apply List.Nodup.map (fun x y h => congrArg Piece.row h)
    exact List.Nodup.filter _ List.nodup_range
  · have hx : (axisCells leaf.depth leaf.x).Nodup := List.Nodup.filter _ List.nodup_range
    refine hx.imp fun {a b} hab x hx₁ hx₂ => ?_
    obtain ⟨i, _, hi⟩ := List.mem_map.mp hx₁
    obtain ⟨j, _, hj⟩ := List.mem_map.mp hx₂
    exact hab (congrArg Piece.col (hi.trans hj.symm))

theorem orderedPieces_full_nodup : (orderedPieces fullLeaves).Nodup := by
  unfold orderedPieces
  apply List.Nodup.mergeSort
  apply List.nodup_flatMap.mpr
  refine ⟨fun leaf _ => piecesOf_nodup leaf, full_leaves_nodup.imp ?_⟩
  intro a b hab p ha hb
  exact hab ((mem_piecesOf.mp ha).1.symm.trans (mem_piecesOf.mp hb).1)

private theorem sum_of_at_most_one {α : Type*} (l : List α) (hf : l.Nodup)
    (good : α → Prop) [DecidablePred good] (weight : α → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hcap : ∀ p ∈ l, weight p ≤ B)
    (huniq : ∀ p ∈ l, ∀ q ∈ l, good p → good q → p = q) :
    (l.map (fun p => if good p then weight p else 0)).sum ≤ B := by
  induction l with
  | nil => simpa using hB
  | cons p tail ih =>
    rw [List.nodup_cons] at hf
    simp only [List.map_cons, List.sum_cons]
    by_cases hp : good p
    · have hzero : (tail.map (fun a => if good a then weight a else 0)) = tail.map fun _ => (0 : ℝ) :=
        List.map_congr_left fun q hq => ite_eq_right (fun hq' =>
          hf.1 ((huniq p List.mem_cons_self q (List.mem_cons_of_mem _ hq) hp hq').symm ▸ hq))
      simpa [hp, hzero] using hcap p List.mem_cons_self
    · simp only [ite_eq_right hp, zero_add]
      exact ih hf.2 (fun q hq => hcap q (List.mem_cons_of_mem _ hq))
        (fun q hq r hr => huniq q (List.mem_cons_of_mem _ hq) r (List.mem_cons_of_mem _ hr))

theorem rectangle_density_le (p : Piece) : (rectangle p).density ≤ (1459 : ℝ) / 500 := by
  have h := CertificateActualChord.tableEntry_le (p.col : ℤ) (p.row : ℤ)
  have h' : (StaticDensityCertificate.entry p.col p.row : ℝ) ≤ 2918 := by
    exact_mod_cast (show StaticDensityCertificate.entry p.col p.row ≤ 2918 by
      simpa [CertificateActualChord.tableEntry] using h)
  unfold rectangle StaticDensityCertificate.density
  push_cast
  linarith

noncomputable def certifiedPlan (cutoff : ℕ) (η : ℝ) (n : ℕ) : Plan :=
  subdividedPlan ((stages fullLeaves).map (latticeStage n)) cutoff η n

theorem certifiedPlan_point_load_le (cutoff : ℕ) (η : ℝ) (n t : ℕ) (hn : 0 < n)
    (v : Point) (hv : v ∈ RawNibbleTarget.grid n) :
    let plan := certifiedPlan cutoff η n
    (∑ j ∈ Finset.range t, if v ∈ plan.rectangle j then plan.increment j else 0) ≤ (1459 : ℝ) / 500 := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  obtain ⟨hx0, hx1, hy0, hy1⟩ := (RawNibbleTarget.mem_grid_iff n v).mp hv
  have hcoords := actual_piece_partition
    (div_nonneg (show 0 ≤ (v.1 : ℝ) by exact_mod_cast hx0) hnR.le)
    ((div_lt_one hnR).mpr (by exact_mod_cast hx1))
    (div_nonneg (show 0 ≤ (v.2 : ℝ) by exact_mod_cast hy0) hnR.le)
    ((div_lt_one hnR).mpr (by exact_mod_cast hy1))
  obtain ⟨p, _, hp⟩ := hcoords
  refine (subdividedPlan_point_load_le _ cutoff η n t v hn
    (latticeStages_density_nonneg _ n (stages_density_nonneg fullLeaves))).trans ?_
  simp only [stages, List.map_map, Function.comp_def]
  apply sum_of_at_most_one _ orderedPieces_full_nodup _ _ _ (by norm_num)
  · intro r _
    exact rectangle_density_le r
  · intro r hr s hs hvr hvs
    exact (hp r ⟨hr, ((mem_latticeStage n (rectangle r) v).mp hvr).2⟩).trans
      (hp s ⟨hs, ((mem_latticeStage n (rectangle s) v).mp hvs).2⟩).symm

theorem certifiedPlan_line_load_le (cutoff : ℕ) (η : ℝ) (n t : ℕ) (v d : Point)
    (hprim : Int.gcd d.1 d.2 = 1) (hpos : 0 < directionSize d) (hd : directionSize d ≤ n) :
    load (certifiedPlan cutoff η n) v d t ≤ 2 * ((1459 : ℝ) / 500) / (directionSize d : ℝ) :=
  NibbleMedDirectionBudget.load_le_two_mul_div_directionSize _ t v d _ (by norm_num)
    (fun x hx => (RawNibbleTarget.mem_grid_iff n x).mp hx) hprim hpos hd
    (fun x hx => certifiedPlan_point_load_le cutoff η n t (hpos.trans_le hd) x hx)

end NibbleCertifiedLineLoad

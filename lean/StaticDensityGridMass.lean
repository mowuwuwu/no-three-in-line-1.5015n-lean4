import StaticDensityCertificate
import RawNibbleTarget

/-! A uniform lower mesh for the 96 by 96 certificate on the integer grid. -/

open GridLineSupports
open scoped BigOperators

namespace StaticDensityGridMass

attribute [local irreducible] StaticDensityCertificate.matrix

theorem sum_getD_eq_sum_map {α β : Type*} [AddCommMonoid β] (xs : List α) (default : α) (f : α → β) :
    (∑ j ∈ Finset.range xs.length, f (xs[j]?.getD default)) = (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getElem?_cons_zero, Option.getD_some, List.getElem?_cons_succ,
      List.map_cons, List.sum_cons, ih, add_comm]

def axisIndex (n : ℕ) (x : ℤ) : ℕ := (96 * x.toNat) / n

private theorem entry_sum :
    (∑ a : Fin 96, ∑ b : Fin 96, StaticDensityCertificate.entry a b) = 13842528 := by
  rw [Fin.sum_univ_eq_sum_range (fun a => ∑ b : Fin 96, StaticDensityCertificate.entry a b)]
  have hsum (a : ℕ) (ha : a ∈ Finset.range 96) :
      (∑ b : Fin 96, StaticDensityCertificate.entry a b) =
        (StaticDensityCertificate.matrix[a]?.getD []).sum := by
    let row := StaticDensityCertificate.matrix[a]?.getD []
    have ha' : a < StaticDensityCertificate.matrix.length := by
      rw [StaticDensityCertificate.matrix_length]
      exact Finset.mem_range.mp ha
    have hlen : row.length = 96 := by
      dsimp [row]
      rw [List.getElem?_eq_getElem ha', Option.getD_some]
      exact (StaticDensityCertificate.row_bounds (List.getElem_mem ha')).1
    rw [Fin.sum_univ_eq_sum_range (fun b => StaticDensityCertificate.entry a b)]
    unfold StaticDensityCertificate.entry
    have h := sum_getD_eq_sum_map row 0 id
    rw [hlen, List.map_id] at h
    exact h
  calc
    _ = ∑ a ∈ Finset.range 96, (StaticDensityCertificate.matrix[a]?.getD []).sum :=
      Finset.sum_congr rfl hsum
    _ = (StaticDensityCertificate.matrix.map List.sum).sum := by
      simpa only [StaticDensityCertificate.matrix_length] using
        sum_getD_eq_sum_map StaticDensityCertificate.matrix [] List.sum
    _ = _ := StaticDensityCertificate.integer_total

private def meshAxis (n : ℕ) (a : Fin 96) (i : Fin (n / 96)) : ℕ :=
  (a.val * n + 95) / 96 + i.val

private theorem meshAxis_spec {n : ℕ} (hn : 0 < n) (a : Fin 96) (i : Fin (n / 96)) :
    meshAxis n a i < n ∧ axisIndex n (meshAxis n a i : ℤ) = a.val := by
  have hlow : a.val * n ≤ 96 * meshAxis n a i := by
    unfold meshAxis
    omega
  have hhigh : 96 * meshAxis n a i < (a.val + 1) * n := by
    have hi := i.isLt
    rw [Nat.add_mul, one_mul]
    unfold meshAxis
    omega
  have hmax : (a.val + 1) * n ≤ 96 * n := Nat.mul_le_mul_right n (Nat.succ_le_of_lt a.isLt)
  refine ⟨by omega, ?_⟩
  simp only [axisIndex, Int.toNat_natCast]
  have h1 : a.val ≤ (96 * meshAxis n a i) / n :=
    (Nat.le_div_iff_mul_le hn).mpr (by simpa only [Nat.mul_comm] using hlow)
  have h2 : (96 * meshAxis n a i) / n < a.val + 1 :=
    (Nat.div_lt_iff_lt_mul hn).mpr (by simpa only [Nat.mul_comm] using hhigh)
  omega

private def meshPoint {n : ℕ} (u : (Fin 96 × Fin 96) × (Fin (n / 96) × Fin (n / 96))) : Point :=
  ((meshAxis n u.1.1 u.2.1 : ℤ), (meshAxis n u.1.2 u.2.2 : ℤ))

private theorem meshPoint_injective {n : ℕ} (hn : 0 < n) : Function.Injective (@meshPoint n) := by
  intro u v h
  have h1 : meshAxis n u.1.1 u.2.1 = meshAxis n v.1.1 v.2.1 := by
    have he := congrArg Prod.fst h
    change (meshAxis n u.1.1 u.2.1 : ℤ) = (meshAxis n v.1.1 v.2.1 : ℤ) at he
    exact_mod_cast he
  have h2 : meshAxis n u.1.2 u.2.2 = meshAxis n v.1.2 v.2.2 := by
    have he := congrArg Prod.snd h
    change (meshAxis n u.1.2 u.2.2 : ℤ) = (meshAxis n v.1.2 v.2.2 : ℤ) at he
    exact_mod_cast he
  have ha : u.1.1 = v.1.1 := Fin.ext ((meshAxis_spec hn _ _).2.symm.trans
    ((congrArg (fun k : ℕ => axisIndex n (k : ℤ)) h1).trans (meshAxis_spec hn _ _).2))
  have hb : u.1.2 = v.1.2 := Fin.ext ((meshAxis_spec hn _ _).2.symm.trans
    ((congrArg (fun k : ℕ => axisIndex n (k : ℤ)) h2).trans (meshAxis_spec hn _ _).2))
  rw [ha] at h1
  rw [hb] at h2
  unfold meshAxis at h1 h2
  exact Prod.ext (Prod.ext ha hb) (Prod.ext (Fin.ext (Nat.add_left_cancel h1)) (Fin.ext (Nat.add_left_cancel h2)))

set_option maxRecDepth 1536 in
theorem grid_entry_mass_lower {n : ℕ} (hn : 0 < n) :
    13842528 * (n / 96) ^ 2 ≤ ∑ v ∈ RawNibbleTarget.grid n,
      StaticDensityCertificate.entry (axisIndex n v.1) (axisIndex n v.2) := by
  let E : ((Fin 96 × Fin 96) × (Fin (n / 96) × Fin (n / 96))) ↪ Point :=
    ⟨meshPoint, meshPoint_injective hn⟩
  let S := Finset.univ.map E
  let w (v : Point) := StaticDensityCertificate.entry (axisIndex n v.1) (axisIndex n v.2)
  have hS : S ⊆ RawNibbleTarget.grid n := by
    intro v hv
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hv
    apply (RawNibbleTarget.mem_grid_iff n (E u)).mpr
    change (0 : ℤ) ≤ (meshAxis n u.1.1 u.2.1 : ℤ) ∧ (meshAxis n u.1.1 u.2.1 : ℤ) < n ∧
      (0 : ℤ) ≤ (meshAxis n u.1.2 u.2.2 : ℤ) ∧ (meshAxis n u.1.2 u.2.2 : ℤ) < n
    exact ⟨Int.natCast_nonneg _, by exact_mod_cast (meshAxis_spec hn u.1.1 u.2.1).1,
      Int.natCast_nonneg _, by exact_mod_cast (meshAxis_spec hn u.1.2 u.2.2).1⟩
  calc
    _ = ∑ p : Fin 96 × Fin 96, ∑ _i : Fin (n / 96) × Fin (n / 96),
        StaticDensityCertificate.entry p.1 p.2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, Fintype.sum_prod_type, entry_sum, pow_two, Nat.cast_id, Nat.mul_comm]
    _ = ∑ v ∈ S, w v := by
      symm
      rw [Finset.sum_map]
      calc
        _ = ∑ p : Fin 96 × Fin 96, ∑ i : Fin (n / 96) × Fin (n / 96), w (E (p, i)) :=
          Fintype.sum_prod_type (fun u : (Fin 96 × Fin 96) × (Fin (n / 96) × Fin (n / 96)) => w (E u))
        _ = _ := Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => by
          change StaticDensityCertificate.entry
            (axisIndex n (meshAxis n p.1 i.1 : ℤ)) (axisIndex n (meshAxis n p.2 i.2 : ℤ)) =
              StaticDensityCertificate.entry p.1 p.2
          rw [(meshAxis_spec hn p.1 i.1).2, (meshAxis_spec hn p.2 i.2).2]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => Nat.zero_le _)

theorem normalized_grid_entry_mass_lower {n : ℕ} (hn : 96 ≤ n) :
    (144193 / 96000 : ℝ) * ((n : ℝ) - 192) ≤
      (∑ v ∈ RawNibbleTarget.grid n,
        (StaticDensityCertificate.entry (axisIndex n v.1) (axisIndex n v.2) : ℝ) / 1000) / n := by
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hn96 : (96 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : n ≤ 96 * (n / 96) + 96 := by omega
  have hdR : (n : ℝ) - 96 ≤ 96 * ((n / 96 : ℕ) : ℝ) := by
    have h : (n : ℝ) ≤ 96 * ((n / 96 : ℕ) : ℝ) + 96 := by exact_mod_cast hd
    linarith
  have hsq := pow_le_pow_left₀ (sub_nonneg.mpr hn96) hdR 2
  have hnum : ((n : ℝ) - 192) * n ≤ 96 ^ 2 * ((n / 96 : ℕ) : ℝ) ^ 2 := by
    nlinarith only [hsq]
  have hm : (13842528 : ℝ) * ((n / 96 : ℕ) : ℝ) ^ 2 ≤
      ∑ v ∈ RawNibbleTarget.grid n, (StaticDensityCertificate.entry (axisIndex n v.1) (axisIndex n v.2) : ℝ) := by
    exact_mod_cast grid_entry_mass_lower hn0
  rw [← Finset.sum_div]
  apply (le_div_iff₀ hnR).mpr
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 1000)).mpr
  nlinarith only [hnum, hm]

end StaticDensityGridMass

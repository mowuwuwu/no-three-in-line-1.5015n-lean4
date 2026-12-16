import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace CertificateLeafCover

/-- A half-open span in the full finest-grid Morton enumeration. -/
structure Span where
  start : Nat
  stop : Nat
deriving Repr, DecidableEq

def scan : Nat → List Span → Nat → Bool
  | cursor, [], finish => decide (cursor = finish)
  | cursor, span :: rest, finish =>
      decide (cursor = span.start) && decide (span.start < span.stop) &&
        scan span.stop rest finish

theorem scan_length {cursor finish : Nat} {spans : List Span}
    (h : scan cursor spans finish = true) : cursor ≤ finish := by
  induction spans generalizing cursor with
  | nil => simpa [scan] using Nat.le_of_eq (by simpa [scan] using h : cursor = finish)
  | cons span rest ih =>
    simp only [scan, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.le.trans (h.1.2.le.trans (ih h.2))

/-- A successful scan guarantees that every finest-grid Morton index lies in a source span. -/
theorem scan_covers {cursor finish pixel : Nat} {spans : List Span}
    (h : scan cursor spans finish = true) (ha : cursor ≤ pixel) (hb : pixel < finish) :
    ∃ span ∈ spans, span.start ≤ pixel ∧ pixel < span.stop := by
  induction spans generalizing cursor with
  | nil =>
    have he : cursor = finish := by simpa [scan] using h
    omega
  | cons span rest ih =>
    simp only [scan, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hp : pixel < span.stop
    · exact ⟨span, List.mem_cons_self, h.1.1.symm ▸ ha, hp⟩
    · obtain ⟨s, hs, hsa, hsb⟩ := ih h.2 (Nat.le_of_not_gt hp)
      exact ⟨s, List.mem_cons_of_mem _ hs, hsa, hsb⟩

/-- Independently reduced scan blocks compose at their checked common endpoint. -/
theorem scan_append {cursor middle finish : Nat} {left right : List Span}
    (hl : scan cursor left middle = true) (hr : scan middle right finish = true) :
    scan cursor (left ++ right) finish = true := by
  induction left generalizing cursor with
  | nil =>
    have he : cursor = middle := by simpa [scan] using hl
    simpa [he] using hr
  | cons span rest ih =>
    simp only [scan, Bool.and_eq_true, decide_eq_true_eq] at hl
    simp only [List.cons_append, scan, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hl.1, ih hl.2⟩

theorem scan_lower_bound {cursor finish : Nat} {spans : List Span}
    (h : scan cursor spans finish = true) : ∀ span ∈ spans, cursor ≤ span.start := by
  induction spans generalizing cursor with
  | nil => simp
  | cons span rest ih =>
    simp only [scan, Bool.and_eq_true, decide_eq_true_eq] at h
    intro s hs
    rcases List.mem_cons.mp hs with he | ht
    · simpa [he] using h.1.1.le
    · exact h.1.1.le.trans (h.1.2.le.trans (ih h.2 s ht))

theorem scan_pairwise_disjoint {cursor finish : Nat} {spans : List Span}
    (h : scan cursor spans finish = true) :
    spans.Pairwise (fun a b => a.stop ≤ b.start) := by
  induction spans generalizing cursor with
  | nil => exact List.Pairwise.nil
  | cons span rest ih =>
    simp only [scan, Bool.and_eq_true, decide_eq_true_eq] at h
    exact List.Pairwise.cons (scan_lower_bound h.2) (ih h.2)

/-- Base-four subdivision codes count the square leaves of a dyadic quadtree. -/
def morton : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | d+1, x, y => 4 * morton d (x/2) (y/2) + (2*(x%2) + y%2)

theorem morton_lt (d x y : Nat) : morton d x y < 4^d := by
  induction d generalizing x y with
  | zero => simp [morton]
  | succ d ih =>
    have h := ih (x/2) (y/2)
    simp only [morton, pow_succ]
    omega

/-- A level-`d` leaf is the span of its (2^r) by (2^r) descendants. -/
def leafSpan (d r x y : Nat) : Span :=
  ⟨morton d x y * 4^r, (morton d x y+1)*4^r⟩

theorem morton_refinement (d r x y : Nat) :
    morton (d+r) x y = morton d (x/2^r) (y/2^r)*4^r + morton r x y := by
  induction r generalizing x y with
  | zero => simp [morton]
  | succ r ih =>
    rw [Nat.add_succ]
    simp only [morton]
    rw [ih]
    have hx : x / 2 / 2^r = x / 2^(r+1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm (2^r)]
    have hy : y / 2 / 2^r = y / 2^(r+1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm (2^r)]
    rw [hx, hy, pow_succ]
    ring

theorem descendant_in_span (d r x y : Nat) :
    (leafSpan d r (x/2^r) (y/2^r)).start ≤ morton (d+r) x y ∧
      morton (d+r) x y < (leafSpan d r (x/2^r) (y/2^r)).stop := by
  rw [morton_refinement]
  have h := morton_lt r x y
  simp only [leafSpan, Nat.add_mul, one_mul]
  omega

theorem morton_injective {d x y u v : Nat}
    (hx : x < 2^d) (hy : y < 2^d) (hu : u < 2^d) (hv : v < 2^d)
    (he : morton d x y = morton d u v) : x = u ∧ y = v := by
  induction d generalizing x y u v with
  | zero => simp only [pow_zero] at hx hy hu hv; omega
  | succ d ih =>
    simp only [pow_succ] at hx hy hu hv
    simp only [morton] at he
    have hc : morton d (x/2) (y/2) = morton d (u/2) (v/2) := by omega
    obtain ⟨h1, h2⟩ := ih (by omega) (by omega) (by omega) (by omega) hc
    omega

structure Leaf where
  depth : Nat
  x : Nat
  y : Nat
deriving Repr, DecidableEq

def Leaf.span (D : Nat) (leaf : Leaf) : Span :=
  leafSpan leaf.depth (D-leaf.depth) leaf.x leaf.y

def Leaf.Valid (D : Nat) (leaf : Leaf) : Prop :=
  leaf.depth ≤ D ∧ leaf.x < 2^leaf.depth ∧ leaf.y < 2^leaf.depth

private theorem equal_span_index {a b p n : Nat}
    (hLa : a*p ≤ n) (hUa : n < (a+1)*p)
    (hLb : b*p ≤ n) (hUb : n < (b+1)*p) : a = b := by
  by_contra h
  rcases lt_or_gt_of_ne h with h | h
  · have hb := Nat.mul_le_mul_right p (show a+1 ≤ b by omega)
    omega
  · have ha := Nat.mul_le_mul_right p (show b+1 ≤ a by omega)
    omega

theorem scan_covers_pixel {D x y : Nat} {leaves : List Leaf}
    (hvalid : ∀ leaf ∈ leaves, leaf.Valid D)
    (hs : scan 0 (leaves.map (Leaf.span D)) (4^D) = true)
    (hx : x < 2^D) (hy : y < 2^D) :
    ∃ leaf ∈ leaves, x / 2^(D-leaf.depth) = leaf.x ∧ y / 2^(D-leaf.depth) = leaf.y := by
  obtain ⟨span, hspan, hl, hh⟩ := scan_covers hs
    (Nat.zero_le (morton D x y)) (morton_lt D x y)
  obtain ⟨leaf, hleaf, rfl⟩ := List.mem_map.mp hspan
  have hv := hvalid leaf hleaf
  have hdepth : leaf.depth ≤ D := hv.1
  have he : leaf.depth+(D-leaf.depth) = D := by omega
  have hxy := descendant_in_span leaf.depth (D-leaf.depth) x y
  rw [he] at hxy
  have hm := equal_span_index hxy.1 hxy.2 hl hh
  have hpow : 2^D = 2^leaf.depth * 2^(D-leaf.depth) := by
    rw [← pow_add, he]
  have hxc : x / 2^(D-leaf.depth) < 2^leaf.depth :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mpr (hpow ▸ hx)
  have hyc : y / 2^(D-leaf.depth) < 2^leaf.depth :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mpr (hpow ▸ hy)
  exact ⟨leaf, hleaf, morton_injective hxc hyc hv.2.1 hv.2.2 hm⟩

/-- Closed dyadic leaves also cover points on the outer boundary. -/
def Leaf.Covers (leaf : Leaf) (x y : ℝ) : Prop :=
  (leaf.x : ℝ) / 2^leaf.depth ≤ x ∧ x ≤ ((leaf.x : ℝ)+1) / 2^leaf.depth ∧
  (leaf.y : ℝ) / 2^leaf.depth ≤ y ∧ y ≤ ((leaf.y : ℝ)+1) / 2^leaf.depth

private theorem point_to_pixel {m : Nat} (hm : 0 < m) {x : ℝ}
    (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    ∃ i : Nat, i < m ∧ (i : ℝ) ≤ x*m ∧ x*m ≤ (i : ℝ)+1 := by
  by_cases h : x = 1
  · subst x
    have hs : m-1+1 = m := by omega
    have hsR : ((m-1 : Nat) : ℝ)+1 = (m : ℝ) := by exact_mod_cast hs
    refine ⟨m-1, by omega, ?_, ?_⟩
    · linarith only [hsR]
    · simp [hsR]
  · have hx : x < 1 := lt_of_le_of_ne h1 h
    let i := (⌊x*(m : ℝ)⌋).toNat
    have hiZ : (i : ℤ) = ⌊x*(m : ℝ)⌋ :=
      Int.toNat_of_nonneg (Int.floor_nonneg.mpr (mul_nonneg h0 (by positivity)))
    have hiR : (i : ℝ) = (⌊x*(m : ℝ)⌋ : ℤ) := by exact_mod_cast hiZ
    have hxM : x * (m : ℝ) < (m : ℝ) := by
      simpa only [one_mul] using mul_lt_mul_of_pos_right hx (by exact_mod_cast hm)
    have hiM : ⌊x*(m : ℝ)⌋ < (m : ℤ) := Int.floor_lt.mpr (by simpa using hxM)
    have hiMnat : i < m := by exact_mod_cast hiZ.symm ▸ hiM
    refine ⟨i, hiMnat, ?_, ?_⟩
    · rw [hiR]
      exact Int.floor_le _
    · rw [hiR]
      exact (Int.lt_floor_add_one _).le

private theorem ancestor_covers_coordinate {m p q i a : Nat} {x : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hm : m = p*q) (h : i/q = a)
    (hl : (i : ℝ) ≤ x*m) (hu : x*m ≤ (i : ℝ)+1) :
    (a : ℝ)/p ≤ x ∧ x ≤ ((a : ℝ)+1)/p := by
  have haL : a*q ≤ i := by simpa [h, Nat.mul_comm] using Nat.mul_div_le i q
  have haU : i+1 ≤ (a+1)*q := by
    have hi : i / q < a+1 := by omega
    exact (Nat.div_lt_iff_lt_mul hq).mp hi
  have hlR : (a : ℝ)*q ≤ i := by exact_mod_cast haL
  have huR : (i : ℝ)+1 ≤ ((a : ℝ)+1)*q := by exact_mod_cast haU
  have hpR : (0:ℝ) < p := by exact_mod_cast hp
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have hmR : (m : ℝ) = (p : ℝ)*q := by exact_mod_cast hm
  constructor
  · apply (div_le_iff₀ hpR).mpr
    apply le_of_mul_le_mul_right _ hqR
    rw [mul_assoc, ← hmR]
    exact hlR.trans hl
  · apply (le_div_iff₀ hpR).mpr
    apply le_of_mul_le_mul_right _ hqR
    rw [mul_assoc, ← hmR]
    exact hu.trans huR

private theorem pixel_order {m i j : Nat} (hm : 0 < m) {x y : ℝ} (hxy : x ≤ y)
    (hil : (i : ℝ) ≤ x*m) (hju : y*m ≤ (j : ℝ)+1) : i ≤ j ∨ x = y := by
  by_cases h : i ≤ j
  · exact Or.inl h
  · have hji : (j : ℝ)+1 ≤ i := by
      exact_mod_cast (show j+1 ≤ i by omega)
    have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
    exact Or.inr (le_antisymm hxy (le_of_mul_le_mul_right (hju.trans (hji.trans hil)) hmR))

private theorem ordered_points_to_pixels {m : Nat} (hm : 0 < m) {x y : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hxy : x ≤ y) :
    ∃ i j : Nat, i < m ∧ j < m ∧ i ≤ j ∧
      (i : ℝ) ≤ x*m ∧ x*m ≤ (i : ℝ)+1 ∧ (j : ℝ) ≤ y*m ∧ y*m ≤ (j : ℝ)+1 := by
  obtain ⟨i, hi, hil, hiu⟩ := point_to_pixel hm hx0 hx1
  obtain ⟨j, hj, hjl, hju⟩ := point_to_pixel hm hy0 hy1
  rcases pixel_order hm hxy hil hju with hij | rfl
  · exact ⟨i, j, hi, hj, hij, hil, hiu, hjl, hju⟩
  · exact ⟨i, i, hi, hi, le_rfl, hil, hiu, hil, hiu⟩

private theorem pixel_leaf_covers {D i j : Nat} {leaf : Leaf} (hdepth : leaf.depth ≤ D)
    {x y : ℝ} (hix : i / 2^(D-leaf.depth) = leaf.x) (hjy : j / 2^(D-leaf.depth) = leaf.y)
    (hil : (i : ℝ) ≤ x*(2^D : Nat)) (hih : x*(2^D : Nat) ≤ (i : ℝ)+1)
    (hjl : (j : ℝ) ≤ y*(2^D : Nat)) (hjh : y*(2^D : Nat) ≤ (j : ℝ)+1) :
    leaf.Covers x y := by
  have hp : 0 < (2:Nat)^leaf.depth := by positivity
  have hq : 0 < (2:Nat)^(D-leaf.depth) := by positivity
  have hM : (2:Nat)^D = 2^leaf.depth * 2^(D-leaf.depth) := by
    rw [← pow_add, Nat.add_sub_of_le hdepth]
  have hX := ancestor_covers_coordinate hp hq hM hix hil hih
  have hY := ancestor_covers_coordinate hp hq hM hjy hjl hjh
  push_cast at hX hY
  exact ⟨hX.1, hX.2, hY.1, hY.2⟩

theorem scan_covers_closed_square {D : Nat} {leaves : List Leaf}
    (hvalid : ∀ leaf ∈ leaves, leaf.Valid D)
    (hs : scan 0 (leaves.map (Leaf.span D)) (4^D) = true)
    {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ∃ leaf ∈ leaves, leaf.Covers x y := by
  obtain ⟨i, hi, hil, hih⟩ := point_to_pixel (m := 2^D) (by positivity) hx0 hx1
  obtain ⟨j, hj, hjl, hjh⟩ := point_to_pixel (m := 2^D) (by positivity) hy0 hy1
  obtain ⟨leaf, hleaf, hix, hjy⟩ := scan_covers_pixel hvalid hs hi hj
  exact ⟨leaf, hleaf, pixel_leaf_covers (hvalid leaf hleaf).1 hix hjy hil hih hjl hjh⟩

theorem scan_covers_closed_upper_triangle {D : Nat} {leaves : List Leaf}
    (hvalid : ∀ leaf ∈ leaves, leaf.Valid D)
    (hs : scan 0 (leaves.map (Leaf.span D)) (4^D) = true)
    {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hxy : x ≤ y) :
    ∃ leaf ∈ leaves, leaf.x ≤ leaf.y ∧ leaf.Covers x y := by
  obtain ⟨i, j, hi, hj, hij, hil, hih, hjl, hjh⟩ :=
    ordered_points_to_pixels (m := 2^D) (by positivity) hx0 hx1 hy0 hy1 hxy
  obtain ⟨leaf, hleaf, hix, hjy⟩ := scan_covers_pixel hvalid hs hi hj
  refine ⟨leaf, hleaf, ?_, pixel_leaf_covers (hvalid leaf hleaf).1 hix hjy hil hih hjl hjh⟩
  rw [← hix, ← hjy]
  exact Nat.div_le_div_right hij

def Leaf.toLocal (cx cy : Nat) (leaf : Leaf) : Leaf :=
  ⟨leaf.depth, leaf.x-cx*2^leaf.depth, leaf.y-cy*2^leaf.depth⟩

def Leaf.withBaseDepth (base : Nat) (leaf : Leaf) : Leaf :=
  ⟨base+leaf.depth, leaf.x, leaf.y⟩

private theorem lift_coordinate (base depth c a : Nat) (v : ℝ) (hc : a / 2^depth = c)
    (hL : ((a-c*2^depth : Nat) : ℝ) / 2^depth ≤ 2^base*v-c)
    (hU : 2^base*v-c ≤ (((a-c*2^depth : Nat) : ℝ)+1) / 2^depth) :
    (a : ℝ)/2^(base+depth) ≤ v ∧ v ≤ ((a : ℝ)+1)/2^(base+depth) := by
  have hcA : c*2^depth ≤ a := by
    simpa [hc, Nat.mul_comm] using Nat.mul_div_le a (2^depth)
  have hcast : ((a-c*2^depth : Nat) : ℝ) = (a : ℝ)-(c : ℝ)*2^depth := by
    rw [Nat.cast_sub hcA]; push_cast; rfl
  rw [hcast] at hL hU
  have hpos : 0 < (2 : ℝ)^depth := by positivity
  have hpos' : 0 < (2 : ℝ)^(base+depth) := by positivity
  constructor
  · apply (div_le_iff₀ hpos').mpr
    have hh := (div_le_iff₀ hpos).mp hL
    rw [pow_add]
    linarith only [hh]
  · apply (le_div_iff₀ hpos').mpr
    have hh := (le_div_iff₀ hpos).mp hU
    rw [pow_add]
    linarith only [hh]

theorem local_leaf_lifts {leaf : Leaf} {base cx cy : Nat} {x y : ℝ}
    (hx : leaf.x / 2^leaf.depth = cx) (hy : leaf.y / 2^leaf.depth = cy)
    (h : (leaf.toLocal cx cy).Covers (2^base*x-cx) (2^base*y-cy)) :
    (leaf.withBaseDepth base).Covers x y := by
  rcases h with ⟨hxL, hxU, hyL, hyU⟩
  have hX := lift_coordinate base leaf.depth cx leaf.x x hx hxL hxU
  have hY := lift_coordinate base leaf.depth cy leaf.y y hy hyL hyU
  exact ⟨hX.1, hX.2, hY.1, hY.2⟩

theorem source_scan_covers_rectangle {base D cx cy : Nat} {leaves : List Leaf}
    (hroot : ∀ l ∈ leaves, l.x / 2^l.depth = cx ∧ l.y / 2^l.depth = cy)
    (hvalid : ∀ l ∈ leaves.map (Leaf.toLocal cx cy), l.Valid D)
    (hscan : scan 0 ((leaves.map (Leaf.toLocal cx cy)).map (Leaf.span D)) (4^D) = true)
    {x y : ℝ}
    (hx0 : (cx : ℝ)/2^base ≤ x) (hx1 : x ≤ ((cx : ℝ)+1)/2^base)
    (hy0 : (cy : ℝ)/2^base ≤ y) (hy1 : y ≤ ((cy : ℝ)+1)/2^base) :
    ∃ l ∈ leaves, (l.withBaseDepth base).Covers x y := by
  have hp : 0 < (2 : ℝ)^base := by positivity
  have hxL := (div_le_iff₀ hp).mp hx0
  have hxU := (le_div_iff₀ hp).mp hx1
  have hyL := (div_le_iff₀ hp).mp hy0
  have hyU := (le_div_iff₀ hp).mp hy1
  obtain ⟨localLeaf, hl, hc⟩ := scan_covers_closed_square hvalid hscan
    (x := 2^base*x-cx) (y := 2^base*y-cy)
    (by linarith only [hxL]) (by linarith only [hxU])
    (by linarith only [hyL]) (by linarith only [hyU])
  obtain ⟨source, hs, rfl⟩ := List.mem_map.mp hl
  exact ⟨source, hs, local_leaf_lifts (hroot source hs).1 (hroot source hs).2 hc⟩

def Leaf.reflect (leaf : Leaf) : Leaf := ⟨leaf.depth, leaf.y, leaf.x⟩

theorem reflected_box_cover {leaf : Leaf} {x y : ℝ} (h : leaf.Covers y x) :
    leaf.reflect.Covers x y :=
  ⟨h.2.2.1, h.2.2.2, h.1, h.2.1⟩

/-- Diagonal leaves are included once. -/
def reflectedLeaves (upper : List Leaf) : List Leaf :=
  upper ++ (upper.filter fun l => l.x != l.y).map Leaf.reflect

theorem reflected_leaves_cover {upper : List Leaf}
    (h : ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → x ≤ y →
      ∃ l ∈ upper, l.Covers x y)
    {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ∃ l ∈ reflectedLeaves upper, l.Covers x y := by
  rcases le_total x y with hxy | hyx
  · obtain ⟨l, hl, hc⟩ := h x y hx0 hx1 hy0 hy1 hxy
    exact ⟨l, List.mem_append_left _ hl, hc⟩
  · obtain ⟨l, hl, hc⟩ := h y x hy0 hy1 hx0 hx1 hyx
    have hcover := reflected_box_cover hc
    by_cases he : l.x = l.y
    · have hrefl : l.reflect = l := by
        cases l
        simp_all [Leaf.reflect]
      exact ⟨l, List.mem_append_left _ hl, hrefl ▸ hcover⟩
    · refine ⟨l.reflect, List.mem_append_right _ ?_, hcover⟩
      exact List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨hl, by simpa using he⟩, rfl⟩

/-- Assemble closed coarse-root covers into a cover of the full unit square. -/
theorem cover_from_coarse_roots {base : Nat} {leaves : List Leaf}
    (hroot : ∀ cx cy : Nat, cx < 2^base → cy < 2^base → ∀ x y : ℝ,
      (cx : ℝ)/2^base ≤ x → x ≤ ((cx : ℝ)+1)/2^base →
      (cy : ℝ)/2^base ≤ y → y ≤ ((cy : ℝ)+1)/2^base →
      ∃ leaf ∈ leaves, leaf.Covers x y)
    {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ∃ leaf ∈ leaves, leaf.Covers x y := by
  obtain ⟨cx, hcx, hxL, hxU⟩ := point_to_pixel (m := 2^base) (by positivity) hx0 hx1
  obtain ⟨cy, hcy, hyL, hyU⟩ := point_to_pixel (m := 2^base) (by positivity) hy0 hy1
  have hp : 0 < (2:ℝ)^base := by positivity
  push_cast at hxL hxU hyL hyU
  exact hroot cx cy hcx hcy x y
    ((div_le_iff₀ hp).mpr hxL) ((le_div_iff₀ hp).mpr hxU)
    ((div_le_iff₀ hp).mpr hyL) ((le_div_iff₀ hp).mpr hyU)

theorem cover_upper_from_coarse_roots {base : Nat} {leaves : List Leaf}
    (hroot : ∀ cx cy : Nat, cx ≤ cy → cy < 2^base → ∀ x y : ℝ, x ≤ y →
      (cx : ℝ)/2^base ≤ x → x ≤ ((cx : ℝ)+1)/2^base →
      (cy : ℝ)/2^base ≤ y → y ≤ ((cy : ℝ)+1)/2^base →
      ∃ leaf ∈ leaves, (leaf.withBaseDepth base).Covers x y)
    {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hxy : x ≤ y) :
    ∃ leaf ∈ leaves, (leaf.withBaseDepth base).Covers x y := by
  obtain ⟨cx, cy, _, hcy, hcxy, hxL, hxU, hyL, hyU⟩ :=
    ordered_points_to_pixels (m := 2^base) (by positivity) hx0 hx1 hy0 hy1 hxy
  have hp : 0 < (2:ℝ)^base := by positivity
  push_cast at hxL hxU hyL hyU
  exact hroot cx cy hcxy hcy x y hxy
    ((div_le_iff₀ hp).mpr hxL) ((le_div_iff₀ hp).mpr hxU)
    ((div_le_iff₀ hp).mpr hyL) ((le_div_iff₀ hp).mpr hyU)

def blockCheck (D cx cy start stop : Nat) (leaves : List Leaf) : Bool :=
  leaves.all (fun l => decide (l.x / 2^l.depth = cx ∧ l.y / 2^l.depth = cy)) &&
    (leaves.map (Leaf.toLocal cx cy)).all (fun l =>
      decide (l.depth ≤ D ∧ l.x < 2^l.depth ∧ l.y < 2^l.depth)) &&
    scan start ((leaves.map (Leaf.toLocal cx cy)).map (Leaf.span D)) stop

theorem block_check_append {D cx cy start mid stop : Nat} {a b : List Leaf}
    (ha : blockCheck D cx cy start mid a = true)
    (hb : blockCheck D cx cy mid stop b = true) :
    blockCheck D cx cy start stop (a++b) = true := by
  simp only [blockCheck, Bool.and_eq_true] at ha hb
  have hscan := scan_append ha.2 hb.2
  simp only [blockCheck, List.all_append, List.map_append, Bool.and_eq_true]
  exact ⟨⟨⟨ha.1.1, hb.1.1⟩, ⟨ha.1.2, hb.1.2⟩⟩, hscan⟩

theorem block_check_covers_rectangle {base D cx cy : Nat} {leaves : List Leaf}
    (h : blockCheck D cx cy 0 (4^D) leaves = true) {x y : ℝ}
    (hx0 : (cx : ℝ)/2^base ≤ x) (hx1 : x ≤ ((cx : ℝ)+1)/2^base)
    (hy0 : (cy : ℝ)/2^base ≤ y) (hy1 : y ≤ ((cy : ℝ)+1)/2^base) :
    ∃ l ∈ leaves, (l.withBaseDepth base).Covers x y := by
  simp only [blockCheck, Bool.and_eq_true] at h
  apply source_scan_covers_rectangle (cx := cx) (cy := cy) (D := D) _ _ h.2 hx0 hx1 hy0 hy1
  · intro l hl
    simpa using List.all_eq_true.mp h.1.1 l hl
  · intro l hl
    simpa [Leaf.Valid] using List.all_eq_true.mp h.1.2 l hl

/-- The upper triangle uses original rows. Reflected rows fill only the lower part
    of diagonal roots, and the selected upper pixel has an upper ancestor. -/
theorem block_check_covers_upper {base D cx cy : Nat} {leaves : List Leaf}
    (h : blockCheck D cx cy 0 (4^D) leaves = true) (hcxy : cx ≤ cy)
    {x y : ℝ} (hxy : x ≤ y)
    (hx0 : (cx : ℝ)/2^base ≤ x) (hx1 : x ≤ ((cx : ℝ)+1)/2^base)
    (hy0 : (cy : ℝ)/2^base ≤ y) (hy1 : y ≤ ((cy : ℝ)+1)/2^base) :
    ∃ l ∈ leaves.filter (fun l => decide (l.x ≤ l.y)), (l.withBaseDepth base).Covers x y := by
  by_cases he : cx = cy
  · subst cy
    simp only [blockCheck, Bool.and_eq_true] at h
    have hp : 0 < (2 : ℝ)^base := by positivity
    have hxL := (div_le_iff₀ hp).mp hx0
    have hxU := (le_div_iff₀ hp).mp hx1
    have hyL := (div_le_iff₀ hp).mp hy0
    have hyU := (le_div_iff₀ hp).mp hy1
    have hv : ∀ l ∈ leaves.map (Leaf.toLocal cx cx), l.Valid D := by
      intro l hl
      simpa [Leaf.Valid] using List.all_eq_true.mp h.1.2 l hl
    obtain ⟨localLeaf, hl, horder, hc⟩ := scan_covers_closed_upper_triangle hv h.2
      (x := 2^base*x-cx) (y := 2^base*y-cx)
      (by linarith only [hxL]) (by linarith only [hxU])
      (by linarith only [hyL]) (by linarith only [hyU])
      (sub_le_sub_right (mul_le_mul_of_nonneg_left hxy hp.le) _)
    obtain ⟨leaf, hs, rfl⟩ := List.mem_map.mp hl
    have hroot : leaf.x / 2^leaf.depth = cx ∧ leaf.y / 2^leaf.depth = cx := by
      simpa using List.all_eq_true.mp h.1.1 leaf hs
    have hxl : cx*2^leaf.depth ≤ leaf.x := by
      simpa [hroot.1, Nat.mul_comm] using Nat.mul_div_le leaf.x (2^leaf.depth)
    have hyl : cx*2^leaf.depth ≤ leaf.y := by
      simpa [hroot.2, Nat.mul_comm] using Nat.mul_div_le leaf.y (2^leaf.depth)
    simp only [Leaf.toLocal] at horder
    have hupper : leaf.x ≤ leaf.y := by omega
    exact ⟨leaf, List.mem_filter.mpr ⟨hs, decide_eq_true hupper⟩,
      local_leaf_lifts hroot.1 hroot.2 hc⟩
  · obtain ⟨leaf, hs, hc⟩ := block_check_covers_rectangle h hx0 hx1 hy0 hy1
    simp only [blockCheck, Bool.and_eq_true] at h
    have hroot : leaf.x / 2^leaf.depth = cx ∧ leaf.y / 2^leaf.depth = cy := by
      simpa using List.all_eq_true.mp h.1.1 leaf hs
    have hupper : leaf.x ≤ leaf.y := by
      by_contra! hlt
      have hbad := Nat.div_le_div_right hlt.le (c := 2^leaf.depth)
      rw [hroot.1, hroot.2] at hbad
      exact he (le_antisymm hcxy hbad)
    exact ⟨leaf, List.mem_filter.mpr ⟨hs, decide_eq_true hupper⟩, hc⟩

end CertificateLeafCover










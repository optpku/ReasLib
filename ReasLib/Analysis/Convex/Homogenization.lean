/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yifan Bai, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import ReasLib.Analysis.Convex.Fiberwise

/-!
# Homogenization of convex sets

The homogenized lift sends a vector `x` to `(1, x)`. Taking nonnegative
multiples of lifts of points in the convex hull gives the cone used in the
Lovász–Schrijver construction. The height-one slice recovers the convex hull.

For a convex set in a real module, homogenization gives a convex set of
pairs `(r, x)` with `r ≥ 0` and `x ∈ r • C`. At height one, intersections
recover intersections of the original sets, fiberwise addition recovers
Minkowski addition, and ordinary addition recovers the convex join for
nonempty convex sets.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 3 (set homogenization).
-/

@[expose] public section

variable {n : ℕ}

/-- The homogenized lift `(1, x)` of a vector `x ∈ ℝ^n`. -/
def homogenized_point (x : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.cons 1 x

/-- The homogenized lift preserves affine combinations whose two coefficients sum to one. -/
lemma homogenizedPoint_affineCombination
    {a b : ℝ}
    {x y : Fin n → ℝ}
    (hab : a + b = 1) :
    homogenized_point (a • x + b • y) =
      a • homogenized_point x + b • homogenized_point y := by
  -- Compare the zeroth coordinate and the original coordinates separately.
  ext j
  refine Fin.cases ?_ ?_ j
  · simp [homogenized_point, hab]
  · intro i
    simp [homogenized_point]

/-- The conic hull used by the Lovasz-Schrijver lift, presented as nonnegative multiples of
homogenized points from `conv(P)`. -/
def homogenized_cone (P : Set (Fin n → ℝ)) : Set (Fin (n + 1) → ℝ) :=
  {y | ∃ t : ℝ, 0 ≤ t ∧ ∃ x ∈ convexHull ℝ P, y = t • homogenized_point x}

/-- Membership in `homogenized_cone P` unfolds to a nonnegative scalar multiple of a homogenized
point from `conv(P)`. -/
theorem mem_homogenized_cone_iff
    (P : Set (Fin n → ℝ))
    (y : Fin (n + 1) → ℝ) :
    y ∈ homogenized_cone P ↔
      ∃ t : ℝ, 0 ≤ t ∧ ∃ x ∈ convexHull ℝ P, y = t • homogenized_point x :=
  Iff.rfl

/-- Any point of `Q` gives a zero vector in the homogenized cone by taking scalar `0`. -/
lemma zero_mem_homogenizedCone_of_mem
    {Q : Set (Fin n → ℝ)}
    {x : Fin n → ℝ}
    (hx : x ∈ Q) :
    (0 : Fin (n + 1) → ℝ) ∈ homogenized_cone Q := by
  rw [mem_homogenized_cone_iff]
  refine ⟨0, le_rfl, x, subset_convexHull ℝ Q hx, ?_⟩
  simp

/-- A point of `conv(P)` gives a homogenized point in `homogenized_cone P`. -/
theorem homogenized_point_mem_homogenized_cone
    (P : Set (Fin n → ℝ))
    {x : Fin n → ℝ}
    (hx : x ∈ convexHull ℝ P) :
    homogenized_point x ∈ homogenized_cone P := by
  exact ⟨1, zero_le_one, x, hx, by simp⟩

/-- If the homogenized lift `(1, x)` lies in `homogenized_cone P`, then `x` lies in `conv(P)`. -/
theorem mem_convexHull_of_homogenized_point_mem_homogenized_cone
    (P : Set (Fin n → ℝ))
    {x : Fin n → ℝ}
    (hx : homogenized_point x ∈ homogenized_cone P) :
    x ∈ convexHull ℝ P := by
  rw [mem_homogenized_cone_iff] at hx
  rcases hx with ⟨t, ht, y, hy, hxy⟩
  have ht_one : t = 1 := by
    simpa [homogenized_point] using (congr_fun hxy 0).symm
  have hxy' : x = y := by
    funext i
    simpa [homogenized_point, ht_one] using congr_fun hxy i.succ
  exact hxy' ▸ hy

/-- Nonnegative scaling preserves membership in the homogenized cone. -/
lemma homogenizedCone_nonneg_smul_mem
    (P : Set (Fin n → ℝ))
    {y : Fin (n + 1) → ℝ}
    {a : ℝ}
    (hy : y ∈ homogenized_cone P)
    (ha : 0 ≤ a) :
    a • y ∈ homogenized_cone P := by
  -- Unpack the cone witness and absorb the extra nonnegative factor into its scalar.
  rw [mem_homogenized_cone_iff] at hy ⊢
  rcases hy with ⟨t, ht, x, hx, rfl⟩
  refine ⟨a * t, mul_nonneg ha ht, x, hx, ?_⟩
  simp [smul_smul]

/-- The homogenized cone of a set is closed under addition. -/
lemma homogenizedCone_add_mem
    (P : Set (Fin n → ℝ))
    {y₁ y₂ : Fin (n + 1) → ℝ}
    (hy₁ : y₁ ∈ homogenized_cone P)
    (hy₂ : y₂ ∈ homogenized_cone P) :
    y₁ + y₂ ∈ homogenized_cone P := by
  -- Write both vectors with cone witnesses and normalize by the total scalar.
  rw [mem_homogenized_cone_iff] at hy₁ hy₂ ⊢
  rcases hy₁ with ⟨t₁, ht₁, x₁, hx₁, rfl⟩
  rcases hy₂ with ⟨t₂, ht₂, x₂, hx₂, rfl⟩
  by_cases hsum : t₁ + t₂ = 0
  · -- If the total scalar vanishes, both coefficients are zero and the sum is the zero cone point.
    have ht₁_zero : t₁ = 0 := by
      linarith
    have ht₂_zero : t₂ = 0 := by
      linarith
    refine ⟨0, le_rfl, x₁, hx₁, ?_⟩
    simp [ht₁_zero, ht₂_zero]
  · -- Otherwise the normalized coefficients define a convex combination in `conv(P)`.
    have hsum_nonneg : 0 ≤ t₁ + t₂ := add_nonneg ht₁ ht₂
    have hcoeff₁_nonneg : 0 ≤ t₁ / (t₁ + t₂) := by
      exact div_nonneg ht₁ hsum_nonneg
    have hcoeff₂_nonneg : 0 ≤ t₂ / (t₁ + t₂) := by
      exact div_nonneg ht₂ hsum_nonneg
    have hcoeff_sum : t₁ / (t₁ + t₂) + t₂ / (t₁ + t₂) = 1 := by
      field_simp [hsum]
    have hcombo_mem :
        (t₁ / (t₁ + t₂)) • x₁ + (t₂ / (t₁ + t₂)) • x₂ ∈ convexHull ℝ P := by
      exact (convex_convexHull ℝ P) hx₁ hx₂ hcoeff₁_nonneg hcoeff₂_nonneg hcoeff_sum
    refine ⟨t₁ + t₂, hsum_nonneg,
      (t₁ / (t₁ + t₂)) • x₁ + (t₂ / (t₁ + t₂)) • x₂, hcombo_mem, ?_⟩
    ext j
    refine Fin.cases ?_ ?_ j
    · simp [homogenized_point]
    · intro j
      simp [homogenized_point]
      field_simp [hsum]

/-- Enlarging the base set enlarges its homogenized cone. -/
lemma homogenizedCone_mono
    {P Q : Set (Fin n → ℝ)}
    (hPQ : P ⊆ Q) :
    homogenized_cone P ⊆ homogenized_cone Q := by
  intro y hy
  rw [mem_homogenized_cone_iff] at hy ⊢
  rcases hy with ⟨t, ht, x, hx, rfl⟩
  exact ⟨t, ht, x, convexHull_mono hPQ hx, rfl⟩

/-- A point of the homogenized cone of `P` is its first coordinate times the
homogenized lift of a point of the convex hull of `P`. -/
theorem exists_convexHull_eq_top_smul_of_mem_homogenizedCone
    {P : Set (Fin n → ℝ)}
    {y : Fin (n + 1) → ℝ}
    (hy : y ∈ homogenized_cone P) :
    ∃ x : Fin n → ℝ, x ∈ convexHull ℝ P ∧ y = y 0 • homogenized_point x := by
  rw [mem_homogenized_cone_iff] at hy
  rcases hy with ⟨t, ht, x, hxHull, rfl⟩
  refine ⟨x, hxHull, ?_⟩
  simp [homogenized_point]

/-- A homogenized cone point with positive first coordinate can be
dehomogenized back to a point of the original convex set. -/
lemma exists_eq_smul_homogenizedPoint_of_mem_homogenizedCone
    {P : Set (Fin n → ℝ)}
    (hP_convex : Convex ℝ P)
    {y : Fin (n + 1) → ℝ}
    (hy : y ∈ homogenized_cone P)
    (hy0_pos : 0 < y 0) :
    ∃ x : Fin n → ℝ, x ∈ P ∧ y = y 0 • homogenized_point x := by
  rw [mem_homogenized_cone_iff] at hy
  rcases hy with ⟨t, ht, x, hxHull, rfl⟩
  have hxP : x ∈ P := by
    have hxHull' : x ∈ convexHull ℝ P := hxHull
    rwa [convexHull_eq_self.2 hP_convex] at hxHull'
  refine ⟨x, hxP, ?_⟩
  -- The cone scalar is exactly the first coordinate of the homogenized vector.
  simp [homogenized_point]

/-- Every point of a homogenized cone has nonnegative top coordinate,
because the cone scalar is exactly that top coordinate. -/
lemma top_nonneg_of_mem_homogenizedCone
    {P : Set (Fin n → ℝ)}
    {y : Fin (n + 1) → ℝ}
    (hy : y ∈ homogenized_cone P) :
    0 ≤ y 0 := by
  -- Unpack the cone witness and read off the top coordinate of `t • homogenized_point x`.
  rw [mem_homogenized_cone_iff] at hy
  rcases hy with ⟨t, ht, x, hx, rfl⟩
  simpa [homogenized_point] using ht

/-- A homogenized cone point with zero top coordinate is the zero
vector. -/
lemma eq_zero_of_mem_homogenizedCone_of_top_zero
    {P : Set (Fin n → ℝ)}
    {y : Fin (n + 1) → ℝ}
    (hy : y ∈ homogenized_cone P)
    (hy0 : y 0 = 0) :
    y = 0 := by
  -- Unpack the cone witness and read the cone scalar off the top coordinate.
  rw [mem_homogenized_cone_iff] at hy
  rcases hy with ⟨t, ht, x, hx, rfl⟩
  have ht_zero : t = 0 := by
    simpa [homogenized_point] using hy0
  ext j
  simp [ht_zero]

open scoped Pointwise

section
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The homogenization of a set consists of pairs `(r, x)` with nonnegative `r`
and `x` in the dilation `r • C`, including precisely that dilation at scalar zero. -/
def Set.homogenization (C : Set E) : Set (ℝ × E) :=
  {p | 0 ≤ p.1 ∧ p.2 ∈ p.1 • C}

/-- Push a scalar factor through membership in a scaled set. -/
private lemma coneSet_smul_mem {C : Set E} {r a : Real}
    {x : E} (hx : x ∈ r • C) : a • x ∈ (a * r) • C := by
  rcases (Set.mem_smul_set.mp hx) with ⟨y, hy, rfl⟩
  exact (Set.mem_smul_set.mpr ⟨y, hy, by simp [smul_smul]⟩)

/-- Convexity combines elements of scaled sets into a larger scaled set. -/
private lemma coneSet_combo_mem {C : Set E} (hC : Convex Real C)
    {r1 r2 a b : Real} {x1 x2 : E}
    (hr1 : 0 ≤ r1) (hr2 : 0 ≤ r2)
    (hx1 : x1 ∈ r1 • C) (hx2 : x2 ∈ r2 • C)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a • x1 + b • x2 ∈ (a * r1 + b * r2) • C := by
  have hx1' : a • x1 ∈ (a * r1) • C :=
    coneSet_smul_mem (a := a) (r := r1) hx1
  have hx2' : b • x2 ∈ (b * r2) • C :=
    coneSet_smul_mem (a := b) (r := r2) hx2
  have hsum :
      a • x1 + b • x2 ∈ (a * r1) • C + (b * r2) • C :=
    (Set.mem_add).2 ⟨a • x1, hx1', b • x2, hx2', rfl⟩
  have hconv :
      (a * r1 + b * r2) • C = (a * r1) • C + (b * r2) • C := by
    have hnonneg1 : 0 ≤ a * r1 := mul_nonneg ha hr1
    have hnonneg2 : 0 ≤ b * r2 := mul_nonneg hb hr2
    simpa using
      (hC.add_smul (p := a * r1) (q := b * r2)
        hnonneg1 hnonneg2)
  simpa [hconv] using hsum

/-- The homogenization of a convex set in a real module is convex. -/
theorem convex_coneSet_of_convex {C : Set E}
    (hC : Convex Real C) :
    Convex Real {p : Real × E | 0 ≤ p.1 ∧ p.2 ∈ p.1 • C} := by
  change Convex Real (Set.homogenization C)
  intro p hp q hq a b ha hb hab
  rcases p with ⟨r1, x1⟩
  rcases q with ⟨r2, x2⟩
  rcases hp with ⟨hr1, hx1⟩
  rcases hq with ⟨hr2, hx2⟩
  have hnonneg : 0 ≤ a * r1 + b * r2 :=
    add_nonneg (mul_nonneg ha hr1) (mul_nonneg hb hr2)
  have hmem :
      a • x1 + b • x2 ∈ (a * r1 + b * r2) • C :=
    coneSet_combo_mem (hC := hC) (hr1 := hr1) (hr2 := hr2)
      (hx1 := hx1) (hx2 := hx2) (ha := ha) (hb := hb)
  refine ⟨?_, ?_⟩
  · simpa using hnonneg
  · simpa using hmem

/-- The fiberwise sum of two homogenized convex sets is convex when the vector
coordinates are added at a common scalar coordinate. -/
theorem Convex.homogenization_fiberwise_add {C1 C2 : Set E}
    (hC1 : Convex ℝ C1) (hC2 : Convex ℝ C2) :
    Convex ℝ {p : ℝ × E |
      ∃ x1 x2 : E, p.2 = x1 + x2 ∧
        (p.1, x1) ∈ Set.homogenization C1 ∧ (p.1, x2) ∈ Set.homogenization C2} := by
  have hset :
      {p : ℝ × E | ∃ x1 x2 : E,
        (p.1, x1) ∈ Set.homogenization C1 ∧ (p.1, x2) ∈ Set.homogenization C2 ∧
          x1 + x2 = p.2} =
      {p : ℝ × E | ∃ x1 x2 : E, p.2 = x1 + x2 ∧
        (p.1, x1) ∈ Set.homogenization C1 ∧ (p.1, x2) ∈ Set.homogenization C2} := by
    apply Set.ext
    intro p
    constructor
    · rintro ⟨x1, x2, hx1, hx2, hsum⟩
      exact ⟨x1, x2, hsum.symm, hx1, hx2⟩
    · rintro ⟨x1, x2, hsum, hx1, hx2⟩
      exact ⟨x1, x2, hx1, hx2, hsum.symm⟩
  rw [← hset]
  exact Convex.fiberwise_add (convex_coneSet_of_convex hC1) (convex_coneSet_of_convex hC2)

/-- For two convex sets, the pairs obtained by adding nonnegative dilation
coefficients at a common vector in the two dilates form a convex set. -/
theorem convex_coneSet_inverseAddition {C1 C2 : Set E}
    (hC1 : Convex ℝ C1) (hC2 : Convex ℝ C2) :
    (let K1 : Set (ℝ × E) := {p | 0 ≤ p.1 ∧ p.2 ∈ p.1 • C1}
     let K2 : Set (ℝ × E) := {p | 0 ≤ p.1 ∧ p.2 ∈ p.1 • C2}
     let K : Set (ℝ × E) := {p |
       ∃ r1 r2 : ℝ, p.1 = r1 + r2 ∧ (r1, p.2) ∈ K1 ∧ (r2, p.2) ∈ K2}
     Convex ℝ K) := by
  let K1 : Set (ℝ × E) := {p | 0 ≤ p.1 ∧ p.2 ∈ p.1 • C1}
  let K2 : Set (ℝ × E) := {p | 0 ≤ p.1 ∧ p.2 ∈ p.1 • C2}
  change Convex ℝ {p : ℝ × E |
    ∃ r1 r2 : ℝ, p.1 = r1 + r2 ∧ (r1, p.2) ∈ K1 ∧ (r2, p.2) ∈ K2}
  have hset :
      {p : ℝ × E | ∃ r1 r2 : ℝ, (r1, p.2) ∈ K1 ∧ (r2, p.2) ∈ K2 ∧ r1 + r2 = p.1} =
      {p : ℝ × E | ∃ r1 r2 : ℝ, p.1 = r1 + r2 ∧ (r1, p.2) ∈ K1 ∧ (r2, p.2) ∈ K2} := by
    apply Set.ext
    intro p
    constructor
    · rintro ⟨r1, r2, hr1, hr2, hsum⟩
      exact ⟨r1, r2, hsum.symm, hr1, hr2⟩
    · rintro ⟨r1, r2, hsum, hr1, hr2⟩
      exact ⟨r1, r2, hr1, hr2, hsum.symm⟩
  rw [← hset]
  exact Convex.fiberwise_add_left (convex_coneSet_of_convex hC1) (convex_coneSet_of_convex hC2)

/-- The unit slice of the homogenization of a set is the original set. -/
lemma Set.mem_homogenization_one_iff {C : Set E} {x : E} :
    ((1 : Real), x) ∈ Set.homogenization C ↔
      x ∈ C := by
  constructor
  · rintro ⟨_, hx⟩
    rcases Set.mem_smul_set.mp hx with ⟨y, hy, hyx⟩
    have hy' : y = x := by
      simpa using hyx
    simpa [hy'] using hy
  · intro hx
    refine ⟨by simp, ?_⟩
    exact Set.mem_smul_set.mpr ⟨x, hx, by simp⟩

/-- A point at height one belongs to both homogenizations exactly when its vector
belongs to the intersection of the base sets. -/
theorem Set.mem_homogenization_inter_one_iff {C1 C2 : Set E} (x : E) :
    (1, x) ∈ Set.homogenization C1 ∩ Set.homogenization C2 ↔ x ∈ C1 ∩ C2 := by
  simp only [Set.mem_inter_iff, Set.mem_homogenization_one_iff]

/-- The intersection of the homogenizations of two convex sets is convex. -/
theorem Convex.homogenization_inter {C1 C2 : Set E}
    (hC1 : Convex ℝ C1) (hC2 : Convex ℝ C2) :
    Convex ℝ (Set.homogenization C1 ∩ Set.homogenization C2) :=
  (convex_coneSet_of_convex hC1).inter (convex_coneSet_of_convex hC2)

/-- Unfolding the cone sum at `λ = 1` yields a decomposition into `C1` and `C2`. -/
private lemma mem_K_iff_exists_add {C1 C2 : Set E} {x : E} :
    (let K1 : Set (Real × E) :=
        {p | 0 ≤ p.1 ∧ p.2 ∈ p.1 • C1}
      let K2 : Set (Real × E) :=
        {p | 0 ≤ p.1 ∧ p.2 ∈ p.1 • C2}
      let K : Set (Real × E) :=
        {p |
          ∃ x1 x2 : E,
            p.2 = x1 + x2 ∧ (p.1, x1) ∈ K1 ∧ (p.1, x2) ∈ K2}
      (1, x) ∈ K) ↔
      ∃ x1 x2 : E, x = x1 + x2 ∧ x1 ∈ C1 ∧ x2 ∈ C2 := by
  dsimp
  constructor
  · rintro ⟨x1, x2, hxsum, hx1, hx2⟩
    refine ⟨x1, x2, ?_, ?_, ?_⟩
    · simpa using hxsum
    · exact (Set.mem_homogenization_one_iff (C := C1) (x := x1)).1 hx1
    · exact (Set.mem_homogenization_one_iff (C := C2) (x := x2)).1 hx2
  · rintro ⟨x1, x2, hxsum, hx1, hx2⟩
    refine ⟨x1, x2, ?_, ?_, ?_⟩
    · simpa using hxsum
    · exact (Set.mem_homogenization_one_iff (C := C1) (x := x1)).2 hx1
    · exact (Set.mem_homogenization_one_iff (C := C2) (x := x2)).2 hx2

/-- At scalar one, adding two homogenized sets in the vector coordinate is equivalent to membership in the Minkowski sum of their base sets. -/
theorem Set.mem_homogenization_fiberwise_add_one_iff {C1 C2 : Set E}
    (x : E) :
    (let K1 : Set (Real × E) :=
        Set.homogenization C1
      let K2 : Set (Real × E) :=
        Set.homogenization C2
      let K : Set (Real × E) :=
        {p |
          ∃ x1 x2 : E,
            p.2 = x1 + x2 ∧ (p.1, x1) ∈ K1 ∧ (p.1, x2) ∈ K2}
      (1, x) ∈ K ↔ x ∈ C1 + C2) := by
  constructor
  · intro hx
    have hx' :=
      (mem_K_iff_exists_add (C1 := C1) (C2 := C2) (x := x)).1 hx
    rcases hx' with ⟨x1, x2, hxsum, hx1, hx2⟩
    exact (Set.mem_add).2 ⟨x1, hx1, x2, hx2, by simpa using hxsum.symm⟩
  · intro hx
    rcases (Set.mem_add).1 hx with ⟨x1, hx1, x2, hx2, hsum⟩
    have hx' : ∃ x1 x2 : E, x = x1 + x2 ∧ x1 ∈ C1 ∧ x2 ∈ C2 :=
      ⟨x1, x2, hsum.symm, hx1, hx2⟩
    exact (mem_K_iff_exists_add (C1 := C1) (C2 := C2) (x := x)).2 hx'

/-- A point at height one in the sum of two homogenizations is a convex
combination of one point from each base set. Both base points are required even
when one coefficient vanishes. -/
theorem Set.mem_homogenization_add_one_iff_exists {C1 C2 : Set E}
    (x : E) :
    (let K1 : Set (ℝ × E) := Set.homogenization C1
      let K2 : Set (ℝ × E) := Set.homogenization C2
      let K : Set (ℝ × E) :=
        {p |
          ∃ r1 r2 : ℝ, ∃ x1 x2 : E,
            p.1 = r1 + r2 ∧ p.2 = x1 + x2 ∧
              (r1, x1) ∈ K1 ∧ (r2, x2) ∈ K2}
      (1, x) ∈ K) ↔
      ∃ r1 r2 : ℝ, ∃ c1 c2 : E,
        0 ≤ r1 ∧ 0 ≤ r2 ∧ r1 + r2 = 1 ∧ c1 ∈ C1 ∧ c2 ∈ C2 ∧
          x = r1 • c1 + r2 • c2 := by
  dsimp
  constructor
  · rintro ⟨r1, r2, x1, x2, hsum, hx, hx1, hx2⟩
    rcases hx1 with ⟨hr1, hx1⟩
    rcases hx2 with ⟨hr2, hx2⟩
    change x1 ∈ r1 • C1 at hx1
    change x2 ∈ r2 • C2 at hx2
    rcases (Set.mem_smul_set.mp hx1) with ⟨c1, hc1, rfl⟩
    rcases (Set.mem_smul_set.mp hx2) with ⟨c2, hc2, rfl⟩
    refine ⟨r1, r2, c1, c2, hr1, hr2, hsum.symm, hc1, hc2, ?_⟩
    exact hx
  · rintro ⟨r1, r2, c1, c2, hr1, hr2, hsum, hc1, hc2, hx⟩
    refine ⟨r1, r2, r1 • c1, r2 • c2, hsum.symm, ?_, ?_, ?_⟩
    · exact hx
    · exact ⟨hr1, Set.smul_mem_smul_set hc1⟩
    · exact ⟨hr2, Set.smul_mem_smul_set hc2⟩

/-- The height-one section of the sum of two homogenizations is the convex
join of the base sets. -/
theorem Set.mem_homogenization_add_one_iff_mem_convexJoin {C1 C2 : Set E}
    (x : E) :
    (let K1 : Set (ℝ × E) := Set.homogenization C1
      let K2 : Set (ℝ × E) := Set.homogenization C2
      let K : Set (ℝ × E) :=
        {p |
          ∃ r1 r2 : ℝ, ∃ x1 x2 : E,
            p.1 = r1 + r2 ∧ p.2 = x1 + x2 ∧
              (r1, x1) ∈ K1 ∧ (r2, x2) ∈ K2}
      (1, x) ∈ K) ↔ x ∈ convexJoin ℝ C1 C2 := by
  constructor
  · intro hx
    rcases (Set.mem_homogenization_add_one_iff_exists x).1 hx with
      ⟨r1, r2, c1, c2, hr1, hr2, hsum, hc1, hc2, hxcomb⟩
    refine (mem_convexJoin (𝕜 := ℝ) (s := C1) (t := C2) (x := x)).2 ?_
    refine ⟨c1, hc1, c2, hc2, ?_⟩
    exact ⟨r1, r2, hr1, hr2, hsum, hxcomb.symm⟩
  · intro hx
    rcases (mem_convexJoin (𝕜 := ℝ) (s := C1) (t := C2) (x := x)).1 hx with
      ⟨c1, hc1, c2, hc2, hxseg⟩
    rcases hxseg with ⟨r1, r2, hr1, hr2, hsum, hxcomb⟩
    refine (Set.mem_homogenization_add_one_iff_exists (C1 := C1) (C2 := C2) (x := x)).2 ?_
    exact ⟨r1, r2, c1, c2, hr1, hr2, hsum, hc1, hc2, hxcomb.symm⟩

/-- For two nonempty convex sets, the height-one section of the sum of their
homogenizations is the convex hull of their union. -/
theorem Set.mem_homogenization_add_one_iff_mem_convexHull_union {C1 C2 : Set E}
    (hC1 : Convex ℝ C1) (hC2 : Convex ℝ C2)
    (hC1ne : C1.Nonempty) (hC2ne : C2.Nonempty) (x : E) :
    (let K1 : Set (ℝ × E) := Set.homogenization C1
      let K2 : Set (ℝ × E) := Set.homogenization C2
      let K : Set (ℝ × E) :=
        {p |
          ∃ r1 r2 : ℝ, ∃ x1 x2 : E,
            p.1 = r1 + r2 ∧ p.2 = x1 + x2 ∧
              (r1, x1) ∈ K1 ∧ (r2, x2) ∈ K2}
      (1, x) ∈ K ↔ x ∈ convexHull ℝ (C1 ∪ C2)) := by
  simpa only [hC1.convexHull_union hC2 hC1ne hC2ne] using
    (Set.mem_homogenization_add_one_iff_mem_convexJoin (C1 := C1) (C2 := C2) x)

/-- The sum of the homogenizations of two convex sets is convex. -/
theorem Convex.homogenization_add {C1 C2 : Set E}
    (hC1 : Convex ℝ C1) (hC2 : Convex ℝ C2) :
    (let K1 : Set (ℝ × E) := Set.homogenization C1
      let K2 : Set (ℝ × E) := Set.homogenization C2
      let K : Set (ℝ × E) :=
        {p |
          ∃ r1 r2 : ℝ, ∃ x1 x2 : E,
            p.1 = r1 + r2 ∧ p.2 = x1 + x2 ∧
              (r1, x1) ∈ K1 ∧ (r2, x2) ∈ K2}
      Convex ℝ K) := by
  let K : Set (ℝ × E) := {p |
    ∃ r1 r2 : ℝ, ∃ x1 x2 : E,
      p.1 = r1 + r2 ∧ p.2 = x1 + x2 ∧
        (r1, x1) ∈ Set.homogenization C1 ∧ (r2, x2) ∈ Set.homogenization C2}
  change Convex ℝ K
  have hK : K = Set.homogenization C1 + Set.homogenization C2 := by
    apply Set.ext
    intro p
    constructor
    · rintro ⟨r1, r2, x1, x2, hr, hx, hx1, hx2⟩
      apply Set.mem_add.mpr
      exact ⟨(r1, x1), hx1, (r2, x2), hx2, Prod.ext hr.symm hx.symm⟩
    · intro hp
      rcases Set.mem_add.mp hp with ⟨⟨r1, x1⟩, hx1, ⟨r2, x2⟩, hx2, hsum⟩
      exact ⟨r1, r2, x1, x2, (congrArg Prod.fst hsum).symm,
        (congrArg Prod.snd hsum).symm, hx1, hx2⟩
  rw [hK]
  exact (convex_coneSet_of_convex hC1).add (convex_coneSet_of_convex hC2)
end

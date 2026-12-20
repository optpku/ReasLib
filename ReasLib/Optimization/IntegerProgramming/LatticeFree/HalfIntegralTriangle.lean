/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Fin.VecNotation
public import ReasLib.Analysis.Convex.SublinearGauge
public import ReasLib.Optimization.IntegerProgramming.LatticeFreeGauge
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import ReasLib.Analysis.Convex.Gauge
import ReasLib.Analysis.Convex.Segment

/-!
# A half-integral lattice-free triangle

The triangle with vertices `(-1 / 2, 0)`, `(3 / 2, 0)`, and `(1 / 2, 2)`
has no interior lattice points. Its four boundary lattice points include
a point in the relative interior of each edge. The module expresses the
gauge about `(1 / 2, 1 / 2)` as the maximum of three normalized facet
functionals and describes the regions where each functional attains the
maximum.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming* (2014), Section 6.5.
-/

public section

namespace LatticeFreeTriangle.HalfIntegral

open scoped IntegerVectorNotation

/-- The triangle `K` with vertices `(-1 / 2, 0)`, `(3 / 2, 0)`, and
`(1 / 2, 2)`. -/
@[expose] def triangle : Set (Fin 2 → ℝ) :=
  convexHull ℝ
    (Set.range fun i : Fin 3 ↦
      match i.1 with
      | 0 => ![(-((1 / 2 : ℝ))), (0 : ℝ)]
      | 1 => ![(3 / 2 : ℝ), (0 : ℝ)]
      | _ => ![(1 / 2 : ℝ), (2 : ℝ)])

/-- The point `f = (1 / 2, 1 / 2)`, written in `ℝ²`. -/
@[expose] noncomputable def center : (Fin 2 → ℝ) :=
  ![(1 / 2 : ℝ), (1 / 2 : ℝ)]

/-- The translated set `K - f`, written as `{r | r + f ∈ K}`. -/
@[expose] def shiftedTriangle : Set (Fin 2 → ℝ) :=
  {r : (Fin 2 → ℝ) | r + center ∈ triangle}

/-- The triangle is the intersection of its three facet halfspaces. -/
lemma triangle_eq_halfspaces :
    triangle =
      {x : (Fin 2 → ℝ) |
        0 ≤ x 1 ∧
          (-2 : ℝ) * x 0 + x 1 ≤ 1 ∧
            (2 : ℝ) * x 0 + x 1 ≤ 3} := by
  apply Set.Subset.antisymm
  · -- Each vertex satisfies the inequalities, and their intersection is convex.
    apply convexHull_min
    · rintro x ⟨i, rfl⟩
      fin_cases i
      · norm_num
      · norm_num
      · norm_num
    · intro x hx y hy a b ha hb hab
      rcases hx with ⟨hx0, hx1, hx2⟩
      rcases hy with ⟨hy0, hy1, hy2⟩
      simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply]
      refine ⟨add_nonneg (mul_nonneg ha hx0) (mul_nonneg hb hy0), ?_, ?_⟩
      · calc
          (-2 : ℝ) * (a * x 0 + b * y 0) + (a * x 1 + b * y 1) =
              a * ((-2 : ℝ) * x 0 + x 1) + b * ((-2 : ℝ) * y 0 + y 1) := by ring
          _ ≤ a * 1 + b * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left hx1 ha) (mul_le_mul_of_nonneg_left hy1 hb)
          _ = 1 := by rw [mul_one, mul_one, hab]
      · calc
          (2 : ℝ) * (a * x 0 + b * y 0) + (a * x 1 + b * y 1) =
              a * ((2 : ℝ) * x 0 + x 1) + b * ((2 : ℝ) * y 0 + y 1) := by ring
          _ ≤ a * 3 + b * 3 :=
            add_le_add (mul_le_mul_of_nonneg_left hx2 ha) (mul_le_mul_of_nonneg_left hy2 hb)
          _ = 3 := by rw [← add_mul, hab, one_mul]
  · intro x hx
    -- The facet inequalities are precisely nonnegativity of the three barycentric weights.
    let w : Fin 3 → ℝ := fun i ↦
      match i.1 with
      | 0 => (3 - 2 * x 0 - x 1) / 4
      | 1 => (2 * x 0 + 1 - x 1) / 4
      | _ => x 1 / 2
    let z : Fin 3 → (Fin 2 → ℝ) := fun i ↦
      match i.1 with
      | 0 => ![(-((1 / 2 : ℝ))), (0 : ℝ)]
      | 1 => ![(3 / 2 : ℝ), (0 : ℝ)]
      | _ => ![(1 / 2 : ℝ), (2 : ℝ)]
    refine mem_convexHull_of_exists_fintype w z ?_ ?_ ?_ ?_
    · intro i
      fin_cases i
      · simp [w]
        linarith [hx.1, hx.2.1, hx.2.2]
      · simp [w]
        linarith [hx.1, hx.2.1, hx.2.2]
      · simp [w]
        linarith [hx.1, hx.2.1, hx.2.2]
    · simp [w, Fin.sum_univ_succ]
      ring
    · intro i
      exact Set.mem_range_self i
    · ext i
      fin_cases i
      · simp [w, z, Fin.sum_univ_succ, Pi.smul_apply]
        ring
      · simp [w, z, Fin.sum_univ_succ, Pi.smul_apply]

/-- `shiftedTriangle` is exactly the translate `K - f`, written by its three
facet inequalities. -/
theorem shiftedTriangle_eq_facets :
    shiftedTriangle =
      {r : (Fin 2 → ℝ) |
        (-2 : ℝ) * r 1 ≤ 1 ∧
          (-((4 / 3 : ℝ))) * r 0 + (2 / 3 : ℝ) * r 1 ≤ 1 ∧
            (4 / 3 : ℝ) * r 0 + (2 / 3 : ℝ) * r 1 ≤ 1} := by
  ext r
  -- Translate the facet description by the fixed point `f = (1/2,1/2)`.
  rw [shiftedTriangle, triangle_eq_halfspaces]
  simp only [Set.mem_ofPred_eq, Pi.add_apply]
  dsimp [center]
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨?_, ?_, ?_⟩
    · linarith
    · linarith
    · linarith
  · rintro ⟨h0, h1, h2⟩
    refine ⟨?_, ?_, ?_⟩
    · linarith
    · linarith
    · linarith

/-- The maximum of the three normalized facet functionals. -/
@[expose] noncomputable def facetMax (r : Fin 2 → ℝ) : ℝ :=
  max
    (max ((-2 : ℝ) * r 1) ((-((4 / 3 : ℝ))) * r 0 + (2 / 3 : ℝ) * r 1))
    ((4 / 3 : ℝ) * r 0 + (2 / 3 : ℝ) * r 1)

/-- The facet maximum is nonnegative. -/
lemma facetMax_nonneg (r : Fin 2 → ℝ) :
    0 ≤ facetMax r := by
  -- Negativity of all three branches would force contradictory signs on the coordinates.
  by_contra h
  have hmax : facetMax r < 0 := lt_of_not_ge h
  have h0 : (-2 : ℝ) * r 1 < 0 :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hmax
  have h1 : (-((4 / 3 : ℝ))) * r 0 + (2 / 3 : ℝ) * r 1 < 0 :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hmax
  have h2 : (4 / 3 : ℝ) * r 0 + (2 / 3 : ℝ) * r 1 < 0 :=
    lt_of_le_of_lt (le_max_right _ _) hmax
  linarith

/-- The facet maximum is subadditive. -/
lemma facetMax_add_le (r s : Fin 2 → ℝ) :
    facetMax (r + s) ≤
      facetMax r + facetMax s := by
  have hr0 : (-2 : ℝ) * r 1 ≤ facetMax r :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  have hr1 : (-((4 / 3 : ℝ))) * r 0 + (2 / 3 : ℝ) * r 1 ≤ facetMax r :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  have hr2 : (4 / 3 : ℝ) * r 0 + (2 / 3 : ℝ) * r 1 ≤ facetMax r :=
    le_max_right _ _
  have hs0 : (-2 : ℝ) * s 1 ≤ facetMax s :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  have hs1 : (-((4 / 3 : ℝ))) * s 0 + (2 / 3 : ℝ) * s 1 ≤ facetMax s :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  have hs2 : (4 / 3 : ℝ) * s 0 + (2 / 3 : ℝ) * s 1 ≤ facetMax s :=
    le_max_right _ _
  -- Bound each linear branch separately by the sum of the two maxima.
  unfold facetMax
  refine max_le (max_le ?_ ?_) ?_
  · calc
      (-2 : ℝ) * (r + s) 1 = (-2 : ℝ) * r 1 + (-2 : ℝ) * s 1 := by
        simp only [Pi.add_apply]
        ring
      _ ≤ facetMax r + facetMax s := add_le_add hr0 hs0
  · calc
      (-((4 / 3 : ℝ))) * (r + s) 0 + (2 / 3 : ℝ) * (r + s) 1 =
          ((-((4 / 3 : ℝ))) * r 0 + (2 / 3 : ℝ) * r 1) +
            ((-((4 / 3 : ℝ))) * s 0 + (2 / 3 : ℝ) * s 1) := by
        simp only [Pi.add_apply]
        ring
      _ ≤ facetMax r + facetMax s := add_le_add hr1 hs1
  · calc
      (4 / 3 : ℝ) * (r + s) 0 + (2 / 3 : ℝ) * (r + s) 1 =
          ((4 / 3 : ℝ) * r 0 + (2 / 3 : ℝ) * r 1) +
            ((4 / 3 : ℝ) * s 0 + (2 / 3 : ℝ) * s 1) := by
        simp only [Pi.add_apply]
        ring
      _ ≤ facetMax r + facetMax s := add_le_add hr2 hs2

/-- The facet maximum is positively homogeneous. -/
lemma facetMax_smul
    (r : Fin 2 → ℝ) (c : ℝ) (hc : 0 < c) :
    facetMax (c • r) = c * facetMax r := by
  -- Linearity of each branch and monotonicity of multiplication pull `c` through both maxima.
  simp only [facetMax, Pi.smul_apply, smul_eq_mul]
  have hfirst :
      max (c * ((-2 : ℝ) * r 1))
          (c * ((-((4 / 3 : ℝ))) * r 0 + (2 / 3 : ℝ) * r 1)) =
        c * max ((-2 : ℝ) * r 1)
          ((-((4 / 3 : ℝ))) * r 0 + (2 / 3 : ℝ) * r 1) := by
    symm
    exact mul_max_of_nonneg _ _ hc.le
  have hbranch0 : (-2 : ℝ) * (c * r 1) = c * ((-2 : ℝ) * r 1) := by ring
  have hbranch1 :
      (-((4 / 3 : ℝ))) * (c * r 0) + (2 / 3 : ℝ) * (c * r 1) =
        c * ((-((4 / 3 : ℝ))) * r 0 + (2 / 3 : ℝ) * r 1) := by ring
  have hbranch2 :
      (4 / 3 : ℝ) * (c * r 0) + (2 / 3 : ℝ) * (c * r 1) =
        c * ((4 / 3 : ℝ) * r 0 + (2 / 3 : ℝ) * r 1) := by ring
  rw [hbranch0, hbranch1, hbranch2, hfirst]
  exact (mul_max_of_nonneg _ _ hc.le).symm

/-- The facet maximum is a sublinear function. -/
lemma facetMax_sublinear :
    facetMax.Sublinear := by
  -- Subadditivity and positive homogeneity give sublinearity.
  exact ⟨facetMax_add_le, facetMax_smul⟩

/-- The translated triangle is the unit sublevel set of its facet maximum. -/
lemma shiftedTriangle_eq_unitSublevel :
    shiftedTriangle = sublinear_unit_sublevel_set facetMax := by
  -- A nested maximum is at most one exactly when all three facet inequalities hold.
  rw [shiftedTriangle_eq_facets]
  ext r
  simp [sublinear_unit_sublevel_set, facetMax, and_assoc]

/-- The interior of the shifted triangle is described by strict facet inequalities. -/
lemma mem_interior_shiftedTriangle_iff (r : Fin 2 → ℝ) :
    r ∈ interior shiftedTriangle ↔
      (-2 : ℝ) * r 1 < 1 ∧
        (-((4 / 3 : ℝ))) * r 0 + (2 / 3 : ℝ) * r 1 < 1 ∧
          (4 / 3 : ℝ) * r 0 + (2 / 3 : ℝ) * r 1 < 1 := by
  have hconv : Convex ℝ shiftedTriangle := by
    rw [shiftedTriangle_eq_unitSublevel]
    exact convex_sublinear_unit_sublevel_set facetMax_sublinear
  have hzero : (0 : Fin 2 → ℝ) ∈ interior shiftedTriangle := by
    rw [shiftedTriangle_eq_unitSublevel]
    exact zero_mem_interior_sublinear_unit_sublevel_set facetMax_sublinear
  -- The gauge criterion turns interior membership into strict bounds on all max branches.
  calc
    r ∈ interior shiftedTriangle ↔
        gauge shiftedTriangle r < 1 := by
      exact (gauge_lt_one_iff_mem_interior_of_convex_of_zero_mem_interior hconv hzero).symm
    _ ↔ facetMax r < 1 := by
      rw [shiftedTriangle_eq_unitSublevel]
      rw [gauge_sublinear_unit_sublevel_set_eq facetMax_sublinear
        facetMax_nonneg]
    _ ↔ _ := by
      simp [facetMax, and_assoc]

/-- The interior of the original triangle is described by strict facet inequalities. -/
lemma mem_interior_triangle_iff (x : Fin 2 → ℝ) :
    x ∈ interior triangle ↔
      0 < x 1 ∧
        (-2 : ℝ) * x 0 + x 1 < 1 ∧
          (2 : ℝ) * x 0 + x 1 < 3 := by
  have htranslate :
      shiftedTriangle =
        {r : (Fin 2 → ℝ) | center + r ∈ triangle} := by
    ext r
    simp [shiftedTriangle, add_comm]
  have hmembership :
      x ∈ interior triangle ↔
        x - center ∈ interior shiftedTriangle := by
    rw [htranslate]
    have h := memInterior_setOf_add_mem_iff triangle center
      (x - center)
    simpa [sub_eq_add_neg] using h.symm
  rw [hmembership, mem_interior_shiftedTriangle_iff]
  dsimp [center]
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨?_, ?_, ?_⟩
    · linarith
    · linarith
    · linarith
  · rintro ⟨h0, h1, h2⟩
    refine ⟨?_, ?_, ?_⟩
    · linarith
    · linarith
    · linarith

/-- The triangle contains no embedded integer point in its interior. -/
lemma is_lattice_free_triangle :
    is_lattice_free triangle := by
  rw [is_lattice_free_iff]
  intro z hz
  rcases (mem_interior_triangle_iff (Int.cast ∘ z)).1 hz with
    ⟨hz0, hz1, hz2⟩
  have hz0Real : (0 : ℝ) < (z 1 : ℝ) := by simpa [Function.comp_apply] using hz0
  have hz1Real : (-2 : ℝ) * (z 0 : ℝ) + (z 1 : ℝ) < 1 := by
    simpa [Function.comp_apply] using hz1
  have hz2Real : (2 : ℝ) * (z 0 : ℝ) + (z 1 : ℝ) < 3 := by
    simpa [Function.comp_apply] using hz2
  have hz0' : (0 : ℤ) < z 1 := by exact_mod_cast hz0Real
  have hz1' : (-2 : ℤ) * z 0 + z 1 < 1 := by exact_mod_cast hz1Real
  have hz2' : (2 : ℤ) * z 0 + z 1 < 3 := by exact_mod_cast hz2Real
  omega

/-- The triangle is closed. -/
lemma isClosed_triangle :
    IsClosed triangle := by
  rw [triangle_eq_halfspaces]
  have hcoord1 : Continuous (fun x : (Fin 2 → ℝ) ↦ x 1) := continuous_apply 1
  have hleft : Continuous (fun x : (Fin 2 → ℝ) ↦ (-2 : ℝ) * x 0 + x 1) :=
    (continuous_const.mul (continuous_apply 0)).add (continuous_apply 1)
  have hright : Continuous (fun x : (Fin 2 → ℝ) ↦ (2 : ℝ) * x 0 + x 1) :=
    (continuous_const.mul (continuous_apply 0)).add (continuous_apply 1)
  -- Each defining affine halfspace is closed.
  apply IsClosed.inter
  · exact isClosed_le continuous_const hcoord1
  · apply IsClosed.inter
    · exact isClosed_le hleft continuous_const
    · exact isClosed_le hright continuous_const

/-- The distinguished point lies in the interior of the triangle. -/
lemma center_mem_interior :
    center ∈ interior triangle := by
  -- Substitute `f = (1/2,1/2)` in the strict facet description.
  rw [mem_interior_triangle_iff]
  norm_num [center]

/-- The function `ψ_K`, defined as the gauge of `K - f`. -/
@[expose] noncomputable def cutGauge : (Fin 2 → ℝ) → ℝ :=
  gauge shiftedTriangle

/-- For the translated triangle `K - f`, the function `ψ_K` is the gauge
`max {-2 r₂, -(4 / 3) r₁ + (2 / 3) r₂, (4 / 3) r₁ + (2 / 3) r₂}`. -/
theorem cutGauge_apply
    (r : Fin 2 → ℝ) :
    cutGauge r =
      max
        (max ((-2 : ℝ) * r 1) ((-((4 / 3 : ℝ))) * r 0 + (2 / 3 : ℝ) * r 1))
        ((4 / 3 : ℝ) * r 0 + (2 / 3 : ℝ) * r 1) := by
  -- Identify the gauge of the unit sublevel set with its nonnegative sublinear function.
  rw [cutGauge, shiftedTriangle_eq_unitSublevel]
  exact gauge_sublinear_unit_sublevel_set_eq facetMax_sublinear
    facetMax_nonneg r

/-- The four boundary lattice points of `K`, listed as `(0, 0)`, `(1, 0)`, `(0, 1)`, and
`(1, 1)`. -/
@[expose] def boundaryPoint : Fin 4 → (Fin 2 → ℝ) :=
  fun i ↦
    match i.1 with
    | 0 => ![(0 : ℝ), 0]
    | 1 => ![1, 0]
    | 2 => ![0, 1]
    | _ => ![1, 1]

/-- The four boundary lattice points as integer vectors, in the order of `boundaryPoint`. -/
@[expose] def boundaryIntegerPoint : Fin 4 → (Fin 2 → ℤ) :=
  fun i ↦
    match i.1 with
    | 0 => ![0, 0]
    | 1 => ![1, 0]
    | 2 => ![0, 1]
    | _ => ![1, 1]

/-- Casting an integer boundary point gives the corresponding real boundary point. -/
lemma cast_boundaryIntegerPoint (i : Fin 4) :
    (Int.cast ∘ boundaryIntegerPoint i : (Fin 2 → ℝ)) =
      boundaryPoint i := by
  -- Both sides are the same two-coordinate vector in each of the four cases.
  ext j
  fin_cases i
  · fin_cases j
    · norm_num [boundaryIntegerPoint,
        boundaryPoint, Matrix.vecHead, Matrix.vecTail]
    · norm_num [boundaryIntegerPoint,
        boundaryPoint, Matrix.vecHead, Matrix.vecTail]
  · fin_cases j
    · norm_num [boundaryIntegerPoint,
        boundaryPoint, Matrix.vecHead, Matrix.vecTail]
    · norm_num [boundaryIntegerPoint,
        boundaryPoint, Matrix.vecHead, Matrix.vecTail]
  · fin_cases j
    · norm_num [boundaryIntegerPoint,
        boundaryPoint, Matrix.vecHead, Matrix.vecTail]
    · norm_num [boundaryIntegerPoint,
        boundaryPoint, Matrix.vecHead, Matrix.vecTail]
  · fin_cases j
    · norm_num [boundaryIntegerPoint,
        boundaryPoint, Matrix.vecHead, Matrix.vecTail]
    · norm_num [boundaryIntegerPoint,
        boundaryPoint, Matrix.vecHead, Matrix.vecTail]

/-- Expanding `boundaryPoint` gives the four explicitly listed boundary lattice points. -/
theorem boundaryPoint_apply
    (i : Fin 4) :
    boundaryPoint i =
      match i.1 with
      | 0 => ![(0 : ℝ), 0]
      | 1 => ![1, 0]
      | 2 => ![0, 1]
      | _ => ![1, 1] :=
  rfl

/-- The bottom-facet functional is active exactly on its two comparison halfspaces. -/
lemma facetMax_eq_bottom_iff (r : Fin 2 → ℝ) :
    facetMax r = (-2 : ℝ) * r 1 ↔
      0 ≤ r 0 - 2 * r 1 ∧ r 0 + 2 * r 1 ≤ 0 := by
  constructor
  · intro h
    have hleft :
        (-((4 / 3 : ℝ))) * r 0 + (2 / 3 : ℝ) * r 1 ≤ (-2 : ℝ) * r 1 := by
      calc
        _ ≤ facetMax r :=
          le_trans (le_max_right _ _) (le_max_left _ _)
        _ = _ := h
    have hright :
        (4 / 3 : ℝ) * r 0 + (2 / 3 : ℝ) * r 1 ≤ (-2 : ℝ) * r 1 := by
      calc
        _ ≤ facetMax r := le_max_right _ _
        _ = _ := h
    constructor
    · linarith
    · linarith
  · rintro ⟨hleft, hright⟩
    -- Both competing facet forms lie below the bottom-facet form.
    have hleft' :
        (-((4 / 3 : ℝ))) * r 0 + (2 / 3 : ℝ) * r 1 ≤ (-2 : ℝ) * r 1 := by
      linarith
    have hright' :
        (4 / 3 : ℝ) * r 0 + (2 / 3 : ℝ) * r 1 ≤ (-2 : ℝ) * r 1 := by
      linarith
    unfold facetMax
    rw [max_eq_left hleft', max_eq_left hright']

/-- The left-facet functional is active exactly on its two comparison halfspaces. -/
lemma facetMax_eq_left_iff (r : Fin 2 → ℝ) :
    facetMax r =
        (-((4 / 3 : ℝ))) * r 0 + (2 / 3 : ℝ) * r 1 ↔
      r 0 - 2 * r 1 ≤ 0 ∧ r 0 ≤ 0 := by
  constructor
  · intro h
    have hbottom : (-2 : ℝ) * r 1 ≤
        (-((4 / 3 : ℝ))) * r 0 + (2 / 3 : ℝ) * r 1 := by
      calc
        _ ≤ facetMax r :=
          le_trans (le_max_left _ _) (le_max_left _ _)
        _ = _ := h
    have hright : (4 / 3 : ℝ) * r 0 + (2 / 3 : ℝ) * r 1 ≤
        (-((4 / 3 : ℝ))) * r 0 + (2 / 3 : ℝ) * r 1 := by
      calc
        _ ≤ facetMax r := le_max_right _ _
        _ = _ := h
    constructor
    · linarith
    · linarith
  · rintro ⟨hbottom, hright⟩
    -- Both competing facet forms lie below the left-facet form.
    have hbottom' : (-2 : ℝ) * r 1 ≤
        (-((4 / 3 : ℝ))) * r 0 + (2 / 3 : ℝ) * r 1 := by
      linarith
    have hright' : (4 / 3 : ℝ) * r 0 + (2 / 3 : ℝ) * r 1 ≤
        (-((4 / 3 : ℝ))) * r 0 + (2 / 3 : ℝ) * r 1 := by
      linarith
    unfold facetMax
    rw [max_eq_right hbottom', max_eq_left hright']

/-- The right-facet functional is active exactly on its two comparison halfspaces. -/
lemma facetMax_eq_right_iff (r : Fin 2 → ℝ) :
    facetMax r =
        (4 / 3 : ℝ) * r 0 + (2 / 3 : ℝ) * r 1 ↔
      0 ≤ r 0 ∧ 0 ≤ r 0 + 2 * r 1 := by
  constructor
  · intro h
    have hleft :
        (-((4 / 3 : ℝ))) * r 0 + (2 / 3 : ℝ) * r 1 ≤
          (4 / 3 : ℝ) * r 0 + (2 / 3 : ℝ) * r 1 := by
      calc
        _ ≤ facetMax r :=
          le_trans (le_max_right _ _) (le_max_left _ _)
        _ = _ := h
    have hbottom : (-2 : ℝ) * r 1 ≤
        (4 / 3 : ℝ) * r 0 + (2 / 3 : ℝ) * r 1 := by
      calc
        _ ≤ facetMax r :=
          le_trans (le_max_left _ _) (le_max_left _ _)
        _ = _ := h
    constructor
    · linarith
    · linarith
  · rintro ⟨hleft, hbottom⟩
    -- The right-facet form dominates both other branches.
    have hleft' :
        (-((4 / 3 : ℝ))) * r 0 + (2 / 3 : ℝ) * r 1 ≤
          (4 / 3 : ℝ) * r 0 + (2 / 3 : ℝ) * r 1 := by
      linarith
    have hbottom' : (-2 : ℝ) * r 1 ≤
        (4 / 3 : ℝ) * r 0 + (2 / 3 : ℝ) * r 1 := by
      linarith
    unfold facetMax
    rw [max_eq_right (max_le hbottom' hleft')]

/-- Crossing the bottom facet admits a positive push-off from `(0,0)` into the triangle interior. -/
private lemma exists_bottom_pushOff_mem_interior
    (x : Fin 2 → ℝ) (hx : x 1 < 0) :
    ∃ δ : ℝ, 0 < δ ∧
      (![0, 0] + δ • (![0, 0] - x) : (Fin 2 → ℝ)) ∈ interior triangle := by
  let C : ℝ := 2 * |x 0| + |x 1| + 1
  obtain ⟨δ, hδ, hsmall⟩ := exists_pos_mul_lt zero_lt_one C
  refine ⟨δ, hδ, (mem_interior_triangle_iff _).2 ?_⟩
  have hx0Upper : x 0 ≤ |x 0| := le_abs_self (x 0)
  have hx0Lower : -x 0 ≤ |x 0| := neg_le_abs (x 0)
  have hx1Upper : x 1 ≤ |x 1| := le_abs_self (x 1)
  have hx1Lower : -x 1 ≤ |x 1| := neg_le_abs (x 1)
  have hleftBound : 2 * x 0 - x 1 ≤ C := by
    dsimp [C]
    linarith
  have hrightBound : -2 * x 0 - x 1 ≤ C := by
    dsimp [C]
    linarith
  have hleftSmall : δ * (2 * x 0 - x 1) < 1 := by
    calc
      δ * (2 * x 0 - x 1) ≤ δ * C := mul_le_mul_of_nonneg_left hleftBound hδ.le
      _ = C * δ := mul_comm _ _
      _ < 1 := hsmall
  have hrightSmall : δ * (-2 * x 0 - x 1) < 1 := by
    calc
      δ * (-2 * x 0 - x 1) ≤ δ * C := mul_le_mul_of_nonneg_left hrightBound hδ.le
      _ = C * δ := mul_comm _ _
      _ < 1 := hsmall
  -- The crossed facet becomes strict, while the small multiplier preserves the other margins.
  norm_num [Matrix.vecHead, Matrix.vecTail, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith

/-- Crossing the left facet admits a positive push-off from `(0,1)` into the triangle interior. -/
private lemma exists_left_pushOff_mem_interior
    (x : Fin 2 → ℝ) (hx : 1 < (-2 : ℝ) * x 0 + x 1) :
    ∃ δ : ℝ, 0 < δ ∧
      (![0, 1] + δ • (![0, 1] - x) : (Fin 2 → ℝ)) ∈ interior triangle := by
  let C : ℝ := |x 1 - 1| + |1 - 2 * x 0 - x 1| + 1
  obtain ⟨δ, hδ, hsmall⟩ := exists_pos_mul_lt zero_lt_one C
  refine ⟨δ, hδ, (mem_interior_triangle_iff _).2 ?_⟩
  have hcoordBound : x 1 - 1 ≤ C := by
    have h := le_abs_self (x 1 - 1)
    have hnonneg := abs_nonneg (1 - 2 * x 0 - x 1)
    dsimp [C]
    linarith
  have hrightBound : 1 - 2 * x 0 - x 1 ≤ C := by
    have h := le_abs_self (1 - 2 * x 0 - x 1)
    have hnonneg := abs_nonneg (x 1 - 1)
    dsimp [C]
    linarith
  have hcoordSmall : δ * (x 1 - 1) < 1 := by
    calc
      δ * (x 1 - 1) ≤ δ * C := mul_le_mul_of_nonneg_left hcoordBound hδ.le
      _ = C * δ := mul_comm _ _
      _ < 1 := hsmall
  have hrightSmall : δ * (1 - 2 * x 0 - x 1) < 1 := by
    calc
      δ * (1 - 2 * x 0 - x 1) ≤ δ * C := mul_le_mul_of_nonneg_left hrightBound hδ.le
      _ = C * δ := mul_comm _ _
      _ < 1 := hsmall
  -- The active left inequality is strict by `hx`; the other two retain positive slack.
  norm_num [Matrix.vecHead, Matrix.vecTail, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith

/-- Crossing the right facet admits a positive push-off from `(1,1)` into the triangle interior. -/
private lemma exists_right_pushOff_mem_interior
    (x : Fin 2 → ℝ) (hx : 3 < (2 : ℝ) * x 0 + x 1) :
    ∃ δ : ℝ, 0 < δ ∧
      (![1, 1] + δ • (![1, 1] - x) : (Fin 2 → ℝ)) ∈ interior triangle := by
  let C : ℝ := |x 1 - 1| + |-1 + 2 * x 0 - x 1| + 1
  obtain ⟨δ, hδ, hsmall⟩ := exists_pos_mul_lt zero_lt_one C
  refine ⟨δ, hδ, (mem_interior_triangle_iff _).2 ?_⟩
  have hcoordBound : x 1 - 1 ≤ C := by
    have h := le_abs_self (x 1 - 1)
    have hnonneg := abs_nonneg (-1 + 2 * x 0 - x 1)
    dsimp [C]
    linarith
  have hleftBound : -1 + 2 * x 0 - x 1 ≤ C := by
    have h := le_abs_self (-1 + 2 * x 0 - x 1)
    have hnonneg := abs_nonneg (x 1 - 1)
    dsimp [C]
    linarith
  have hcoordSmall : δ * (x 1 - 1) < 1 := by
    calc
      δ * (x 1 - 1) ≤ δ * C := mul_le_mul_of_nonneg_left hcoordBound hδ.le
      _ = C * δ := mul_comm _ _
      _ < 1 := hsmall
  have hleftSmall : δ * (-1 + 2 * x 0 - x 1) < 1 := by
    calc
      δ * (-1 + 2 * x 0 - x 1) ≤ δ * C := mul_le_mul_of_nonneg_left hleftBound hδ.le
      _ = C * δ := mul_comm _ _
      _ < 1 := hsmall
  -- The active right inequality is strict by `hx`; the other two retain positive slack.
  norm_num [Matrix.vecHead, Matrix.vecTail, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith

/-- A boundary point is interior to a convex enlargement when its push-off is interior. -/
private lemma mem_interior_of_pushOff
    {L : Set (Fin 2 → ℝ)} (hLconv : Convex ℝ L) {x z : Fin 2 → ℝ} (hx : x ∈ L)
    {δ : ℝ} (hδ : 0 < δ)
    (hpush : z + δ • (z - x) ∈ interior L) :
    z ∈ interior L := by
  have hone : 0 < 1 + δ := by linarith
  have hweight0 : 0 < 1 / (1 + δ) := one_div_pos.mpr hone
  have hweight1 : 0 ≤ δ / (1 + δ) := div_nonneg hδ.le hone.le
  have hweights : 1 / (1 + δ) + δ / (1 + δ) = 1 := by
    field_simp [hone.ne']
  rw [eq_convexCombo_pushOff x z hδ]
  exact hLconv.combo_interior_self_mem_interior hpush hx hweight0 hweight1 hweights

/-- The triangle with vertices `(-1 / 2, 0)`, `(3 / 2, 0)`, and `(1 / 2, 2)`
is a maximal lattice-free convex set. -/
theorem is_maximal_lattice_free_triangle :
    is_maximal_lattice_free triangle := by
  rw [is_maximal_lattice_free_iff]
  refine ⟨convex_convexHull ℝ _, is_lattice_free_triangle, ?_⟩
  intro L hKL hLconv hLfree
  apply Set.Subset.antisymm
  · intro x hxL
    by_contra hxK
    rw [triangle_eq_halfspaces] at hxK
    by_cases hbottom : 0 ≤ x 1
    · by_cases hleft : (-2 : ℝ) * x 0 + x 1 ≤ 1
      · have hright : 3 < (2 : ℝ) * x 0 + x 1 := by
          by_contra h
          exact hxK ⟨hbottom, hleft, le_of_not_gt h⟩
        obtain ⟨δ, hδ, hy⟩ :=
          exists_right_pushOff_mem_interior x hright
        have hyL :
            (![1, 1] + δ • (![1, 1] - x) : (Fin 2 → ℝ)) ∈ interior L :=
          interior_mono hKL hy
        have hzL : (![1, 1] : (Fin 2 → ℝ)) ∈ interior L :=
          mem_interior_of_pushOff hLconv hxL hδ hyL
        have hzNot := (is_lattice_free_iff.mp hLfree) (![1, 1] : (Fin 2 → ℤ))
        have hcast : (Int.cast ∘ (![1, 1] : (Fin 2 → ℤ)) : (Fin 2 → ℝ)) = (![1, 1] : (Fin 2 → ℝ)) := by
          ext j
          fin_cases j
          · norm_num [Function.comp_def, Matrix.vecHead, Matrix.vecTail]
          · norm_num [Function.comp_def, Matrix.vecHead, Matrix.vecTail]
        rw [hcast] at hzNot
        exact hzNot hzL
      · have hleft' : 1 < (-2 : ℝ) * x 0 + x 1 := lt_of_not_ge hleft
        obtain ⟨δ, hδ, hy⟩ :=
          exists_left_pushOff_mem_interior x hleft'
        have hyL :
            (![0, 1] + δ • (![0, 1] - x) : (Fin 2 → ℝ)) ∈ interior L :=
          interior_mono hKL hy
        have hzL : (![0, 1] : (Fin 2 → ℝ)) ∈ interior L :=
          mem_interior_of_pushOff hLconv hxL hδ hyL
        have hzNot := (is_lattice_free_iff.mp hLfree) (![0, 1] : (Fin 2 → ℤ))
        have hcast : (Int.cast ∘ (![0, 1] : (Fin 2 → ℤ)) : (Fin 2 → ℝ)) = (![0, 1] : (Fin 2 → ℝ)) := by
          ext j
          fin_cases j
          · norm_num [Function.comp_def, Matrix.vecHead, Matrix.vecTail]
          · norm_num [Function.comp_def, Matrix.vecHead, Matrix.vecTail]
        rw [hcast] at hzNot
        exact hzNot hzL
    · have hbottom' : x 1 < 0 := lt_of_not_ge hbottom
      obtain ⟨δ, hδ, hy⟩ :=
        exists_bottom_pushOff_mem_interior x hbottom'
      have hyL :
          (![0, 0] + δ • (![0, 0] - x) : (Fin 2 → ℝ)) ∈ interior L :=
        interior_mono hKL hy
      have hzL : (![0, 0] : (Fin 2 → ℝ)) ∈ interior L :=
        mem_interior_of_pushOff hLconv hxL hδ hyL
      have hzNot := (is_lattice_free_iff.mp hLfree) (![0, 0] : (Fin 2 → ℤ))
      have hcast : (Int.cast ∘ (![0, 0] : (Fin 2 → ℤ)) : (Fin 2 → ℝ)) = (![0, 0] : (Fin 2 → ℝ)) := by
        ext j
        fin_cases j
        · norm_num [Function.comp_def, Matrix.vecHead, Matrix.vecTail]
        · norm_num [Function.comp_def, Matrix.vecHead, Matrix.vecTail]
      rw [hcast] at hzNot
      exact hzNot hzL
  · exact hKL

/-- The gauge at every translated integer point is at least one. -/
lemma one_le_cutGauge_sub_integerPoint (z : Fin 2 → ℤ) :
    1 ≤ cutGauge ((fun i ↦ (z i : ℝ)) - center) := by
  have hz : (fun i ↦ (z i : ℝ)) ∈ integerVectors 2 :=
    (mem_integerVectors_iff).2 ⟨z, rfl⟩
  have h := one_le_gauge_sub_of_integerPoint
    (B := triangle) (f := center)
    (convex_convexHull ℝ _) is_lattice_free_triangle
    center_mem_interior hz
  -- The project translate uses `r + f`; commute the sum to match the general theorem.
  simpa [cutGauge, shiftedTriangle, add_comm] using h

/-- The gauge is subadditive. -/
lemma cutGauge_add_le (r s : Fin 2 → ℝ) :
    cutGauge (r + s) ≤ cutGauge r + cutGauge s := by
  -- Rewrite to the facet maximum and use its established subadditivity.
  simpa only [cutGauge_apply, facetMax] using
    facetMax_add_le r s

/-- The only integer points with translated gauge at most one are the four listed boundary points. -/
lemma integerPoint_eq_boundary_of_cutGauge_le_one
    (z : Fin 2 → ℤ)
    (hz : cutGauge ((fun i ↦ (z i : ℝ)) - center) ≤ 1) :
    ∃ i : Fin 4, (fun j ↦ (z j : ℝ)) = boundaryPoint i := by
  rw [cutGauge_apply] at hz
  have hbottom :
      (-2 : ℝ) * (((fun i ↦ (z i : ℝ)) - center) 1) ≤ 1 :=
    (le_trans (le_max_left _ _) (le_max_left _ _)).trans hz
  have hleft :
      (-((4 / 3 : ℝ))) * (((fun i ↦ (z i : ℝ)) - center) 0) +
          (2 / 3 : ℝ) * (((fun i ↦ (z i : ℝ)) - center) 1) ≤ 1 :=
    (le_trans (le_max_right _ _) (le_max_left _ _)).trans hz
  have hright :
      (4 / 3 : ℝ) * (((fun i ↦ (z i : ℝ)) - center) 0) +
          (2 / 3 : ℝ) * (((fun i ↦ (z i : ℝ)) - center) 1) ≤ 1 :=
    (le_max_right _ _).trans hz
  have hz1NonnegReal : (0 : ℝ) ≤ (z 1 : ℝ) := by
    dsimp [center] at hbottom
    norm_num [Matrix.vecHead, Matrix.vecTail, Pi.sub_apply] at hbottom
    linarith
  have hleftReal : (-2 : ℝ) * (z 0 : ℝ) + (z 1 : ℝ) ≤ 1 := by
    dsimp [center] at hleft
    norm_num [Matrix.vecHead, Matrix.vecTail, Pi.sub_apply] at hleft
    linarith
  have hrightReal : (2 : ℝ) * (z 0 : ℝ) + (z 1 : ℝ) ≤ 3 := by
    dsimp [center] at hright
    norm_num [Matrix.vecHead, Matrix.vecTail, Pi.sub_apply] at hright
    linarith
  have hz1Nonneg : (0 : ℤ) ≤ z 1 := by exact_mod_cast hz1NonnegReal
  have hleftInt : (-2 : ℤ) * z 0 + z 1 ≤ 1 := by exact_mod_cast hleftReal
  have hrightInt : (2 : ℤ) * z 0 + z 1 ≤ 3 := by exact_mod_cast hrightReal
  have hcases :
      (z 0 = 0 ∧ z 1 = 0) ∨ (z 0 = 1 ∧ z 1 = 0) ∨
        (z 0 = 0 ∧ z 1 = 1) ∨ (z 0 = 1 ∧ z 1 = 1) := by
    omega
  rcases hcases with h00 | h10 | h01 | h11
  · refine ⟨0, ?_⟩
    ext j
    fin_cases j
    · simp [h00, boundaryPoint]
    · simp [h00, boundaryPoint]
  · refine ⟨1, ?_⟩
    ext j
    fin_cases j
    · simp [h10, boundaryPoint]
    · simp [h10, boundaryPoint]
  · refine ⟨2, ?_⟩
    ext j
    fin_cases j
    · simp [h01, boundaryPoint]
    · simp [h01, boundaryPoint]
  · refine ⟨3, ?_⟩
    ext j
    fin_cases j
    · simp [h11, boundaryPoint]
    · simp [h11, boundaryPoint]

end LatticeFreeTriangle.HalfIntegral

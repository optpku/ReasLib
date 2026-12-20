/-
Project credit: https://github.com/TropicalFatFish/ReasBook-integer-programming
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

module

public import ReasLib.Analysis.Convex.DotProductConvexHull
public import ReasLib.Analysis.Convex.MatrixPolyhedron
public import ReasLib.Analysis.Convex.MatrixPolyhedron.ActiveRows
public import ReasLib.Analysis.Convex.MatrixPolyhedron.ExtremeGenerators
public import ReasLib.Analysis.Convex.MatrixPolyhedron.ExtremeRay
public import ReasLib.Analysis.Convex.MatrixPolyhedron.FaceDimension
public import ReasLib.Analysis.Convex.MatrixPolyhedron.Homogenization
public import ReasLib.Analysis.Convex.MatrixPolyhedron.LinearImage
public import ReasLib.Analysis.Convex.MatrixPolyhedron.MinimalFace
public import ReasLib.Analysis.Convex.MatrixPolyhedron.Recession
public import ReasLib.Analysis.Convex.MinimalFace
public import ReasLib.Analysis.Convex.MinkowskiWeyl
public import ReasLib.Analysis.Convex.RecessionCone.AffineSubspace
public import ReasLib.Analysis.Convex.RecessionCone.Quotient
public import ReasLib.Analysis.Convex.RecessionCone.QuotientFace
public import ReasLib.Analysis.Normed.CoordinateDual
public import ReasLib.Geometry.Convex.Cone.Hull
public import ReasLib.Geometry.Convex.Conic
public import ReasLib.LinearAlgebra.Matrix.ColumnHermiteExistence
public import ReasLib.LinearAlgebra.Matrix.Kernel
public import ReasLib.Optimization.Constraints.ExposedFace.ActiveConstraints
public import ReasLib.Optimization.IntegerProgramming.CommonDenominator
public import ReasLib.Optimization.IntegerProgramming.Integral
public import ReasLib.Optimization.IntegerProgramming.IntegerHull
public import ReasLib.Optimization.IntegerProgramming.RationalLinearSystem
public import ReasLib.Optimization.LinearProgramming
public import ReasLib.Optimization.MixedInteger

/-!
# Integral rational polyhedra

A rational polyhedron is integral if and only if each minimal face contains a lattice
point. Equivalently, every linear objective with a finite maximum attains it at a
lattice point, or every integral linear objective with a finite maximum has an
integer optimal value.

The supporting results give finite integral generators for rational recession cones
and use recession directions and integer translations to describe the integer hull.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 4.1.
-/

public section

open scoped BigOperators IntegerVectorNotation Matrix Pointwise
open ReasLib.Optimization.IntegerProgramming

variable {n : ℕ}

/-- A column-reindexed block
matrix acts only through its leading coordinates. -/
private lemma reindexedBlock_mulVec
    {R ι κ κ₁ κ₂ : Type*}
    [Fintype κ] [Fintype κ₁] [Finite κ₂] [Semiring R]
    (e : κ ≃ κ₁ ⊕ κ₂) (M : Matrix ι κ R) (D : Matrix ι κ₁ R)
    (hblock : Matrix.reindex (Equiv.refl _) e M = Matrix.fromCols D 0)
    (z : κ → R) :
    M *ᵥ z = D *ᵥ (fun i ↦ z (e.symm (Sum.inl i))) := by
  classical
  -- Pull the vector through the column equivalence and then discard the zero block.
  -- Local instance justification (proof-local temporary data): the zero tail block is summed only in this proof, and its enumeration does not affect the matrix identity.
  letI : Fintype κ₂ := Fintype.ofFinite κ₂
  have hreindex :=
    Matrix.submatrix_mulVec_equiv M (z ∘ e.symm) (Equiv.refl ι).symm e.symm
  have hcoordinates : (z ∘ e.symm) ∘ e = z := by
    funext j
    exact congrArg z (e.symm_apply_apply j)
  calc
    M *ᵥ z = Matrix.reindex (Equiv.refl _) e M *ᵥ (z ∘ e.symm) := by
      rw [Matrix.reindex_apply, hreindex, Equiv.symm_symm, hcoordinates,
        Equiv.refl_symm]
      rfl
    _ = Matrix.fromCols D 0 *ᵥ (z ∘ e.symm) := by rw [hblock]
    _ = D *ᵥ (fun i ↦ z (e.symm (Sum.inl i))) := by
      simp only [Matrix.fromCols_mulVec, Matrix.zero_mulVec, add_zero]
      rfl

/-- A row of the inverse leading
block becomes the corresponding coordinate row after undoing a column reindexing. -/
private lemma inverseRow_vecMul_reindexedBlock
    {k r : ℕ} (e : Fin n ≃ Fin k ⊕ Fin r)
    (M : Matrix (Fin k) (Fin n) ℚ) (D : Matrix (Fin k) (Fin k) ℚ)
    (hblock : Matrix.reindex (Equiv.refl _) e M = Matrix.fromCols D 0)
    (hD : IsUnit D.det) (i : Fin k) :
    (D⁻¹ i) ᵥ* M = fun j ↦ if e j = Sum.inl i then 1 else 0 := by
  classical
  ext j
  have hentry : ∀ a, M a j = Matrix.fromCols D 0 a (e j) := by
    intro a
    have h := congrFun (congrFun hblock a) (e j)
    simpa [Matrix.reindex_apply] using h
  rw [Matrix.vecMul]
  simp_rw [hentry]
  rcases hj : e j with a | b
  · have hinverse := congrFun (congrFun (D.nonsing_inv_mul hD) i) a
    simpa [hj, dotProduct, Matrix.mul_apply, Matrix.one_apply, eq_comm] using hinverse
  · simp

/-- A direction which preserves all
generators under natural translations is a recession direction of their convex hull. -/
private lemma mem_recessionCone_convexHull_of_natTranslate
    (X : Set (Fin n → ℝ)) {r : Fin n → ℝ}
    (htranslate : ∀ x ∈ X, ∀ m : ℕ, x + (m : ℝ) • r ∈ X) :
    r ∈ recessionCone ℝ (convexHull ℝ X) := by
  rw [mem_recessionCone_iff]
  intro x hx a ha
  obtain ⟨m, hm⟩ := exists_nat_gt a
  have hm_cast : a < (m : ℝ) := by
    exact_mod_cast hm
  have hm_pos : 0 < (m : ℝ) := lt_of_le_of_lt ha hm_cast
  have hshift_subset : (m : ℝ) • r +ᵥ X ⊆ X := by
    intro y hy
    rcases hy with ⟨z, hz, rfl⟩
    simpa [add_comm] using htranslate z hz m
  have hshift : x + (m : ℝ) • r ∈ convexHull ℝ X := by
    have hvadd : (m : ℝ) • r +ᵥ x ∈ (m : ℝ) • r +ᵥ convexHull ℝ X := by
      exact ⟨x, hx, rfl⟩
    rw [← convexHull_vadd] at hvadd
    have hmono := convexHull_mono hshift_subset hvadd
    simpa [add_comm] using hmono
  have hratio : a / (m : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg ha hm_pos.le
    · exact (div_le_one hm_pos).2 hm_cast.le
  have hinterp :=
    (convex_convexHull ℝ X).add_smul_mem hx hshift hratio
  have hratio_scale : (a / (m : ℝ)) * (m : ℝ) = a := by
    field_simp
  -- Interpolation between the original point and its integral translate gives the requested one.
  simpa [smul_smul, hratio_scale] using hinterp

/-- Nonnegative combinations of
listed recession directions remain recession directions. -/
private lemma finitelyGeneratedCone_subset_recessionCone
    {q : ℕ} {Q : Set (Fin n → ℝ)} {rays : Fin q → Fin n → ℝ}
    (hgen : ∀ j, rays j ∈ recessionCone ℝ Q) :
    Conic.finitelyGeneratedCone (R := ℝ) rays ⊆ recessionCone ℝ Q := by
  intro x hx
  rcases PointedCone.mem_hull_range_iff_exists_nonneg_sum.mp hx with ⟨μ, hμ, rfl⟩
  -- Use the pointed-cone structure to sum the nonnegative scalar multiples.
  change (∑ j, μ j • rays j) ∈ recessionPointedCone ℝ Q
  exact Submodule.sum_mem _ fun j _ ↦ smul_mem_recessionCone (hgen j) (hμ j)

/-- Clearing denominators of every
listed rational ray does not change the real cone they generate. -/
theorem common_denominator_scaled_rays_eq_cone
    {q : ℕ} (rays : Fin q → Fin n → ℚ) :
    Conic.finitelyGeneratedCone (R := ℝ)
        (fun j i ↦ (common_denominator_scaled_vector (rays j) i : ℝ)) =
      Conic.finitelyGeneratedCone (R := ℝ) (fun j i ↦ (rays j i : ℝ)) := by
  apply Set.Subset.antisymm
  · intro x hx
    rcases PointedCone.mem_hull_range_iff_exists_nonneg_sum.mp hx with ⟨μ, hμ, hrepr⟩
    refine PointedCone.mem_hull_range_iff_exists_nonneg_sum.mpr
      ⟨fun j ↦ μ j * (rational_vector_common_denominator (rays j) : ℝ), ?_, ?_⟩
    · intro j
      exact mul_nonneg (hμ j) (Nat.cast_nonneg _)
    · calc
        x = ∑ j, μ j • (fun i ↦ (common_denominator_scaled_vector (rays j) i : ℝ)) :=
          hrepr
        _ = ∑ j, (μ j * (rational_vector_common_denominator (rays j) : ℝ)) •
            (fun i ↦ (rays j i : ℝ)) := by
              refine Finset.sum_congr rfl ?_
              intro j _
              rw [common_denominator_scaled_vector_eq_smul_real, smul_smul]
  · intro x hx
    rcases PointedCone.mem_hull_range_iff_exists_nonneg_sum.mp hx with ⟨μ, hμ, hrepr⟩
    have hD : ∀ j, (rational_vector_common_denominator (rays j) : ℝ) ≠ 0 := by
      intro j
      exact_mod_cast rational_vector_common_denominator_ne_zero (rays j)
    refine PointedCone.mem_hull_range_iff_exists_nonneg_sum.mpr
      ⟨fun j ↦ μ j / (rational_vector_common_denominator (rays j) : ℝ), ?_, ?_⟩
    · intro j
      exact div_nonneg (hμ j) (Nat.cast_nonneg _)
    · calc
        x = ∑ j, μ j • (fun i ↦ (rays j i : ℝ)) := hrepr
        _ = ∑ j, (μ j / (rational_vector_common_denominator (rays j) : ℝ)) •
            (fun i ↦ (common_denominator_scaled_vector (rays j) i : ℝ)) := by
              refine Finset.sum_congr rfl ?_
              intro j _
              rw [common_denominator_scaled_vector_eq_smul_real, smul_smul, div_eq_mul_inv,
                mul_assoc, inv_mul_cancel₀ (hD j), mul_one]

/-- The recession cone of a nonempty feasible region with a rational constraint matrix
and a real right-hand side has finitely many integral generators. -/
theorem primal_feasible_region.exists_integral_recession_generators
    {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℝ)
    (h_nonempty : (primal_feasible_region (A.map (Rat.castHom ℝ)) b).Nonempty) :
    ∃ q : ℕ, ∃ rays : Fin q → Fin n → ℤ,
      recessionCone ℝ (primal_feasible_region (A.map (Rat.castHom ℝ)) b) =
        Conic.finitelyGeneratedCone (R := ℝ) (fun j i ↦ (rays j i : ℝ)) := by
  have hrec :=
    polyhedron_recessionCone_eq_homogeneous_solution_set
      (A.map (Rat.castHom ℝ)) b h_nonempty
  rcases exists_rational_matrix_cone_of_rational_matrix_polyhedral_cone A with ⟨q, R, hR⟩
  let raysQ : Fin q → Fin n → ℚ := fun j i ↦ R i j
  let rays : Fin q → Fin n → ℤ := fun j ↦ common_denominator_scaled_vector (raysQ j)
  refine ⟨q, rays, ?_⟩
  -- Pass from the homogeneous inequality system to rational rays, then clear denominators.
  calc
    recessionCone ℝ
        (primal_feasible_region (A.map (Rat.castHom ℝ)) b) =
        (fun A ↦ primal_feasible_region A 0) (A.map (Rat.castHom ℝ)) := by
          exact hrec
    _ = (matrix_cone (R.map (Rat.castHom ℝ)) : Set (Fin n → ℝ)) := hR
    _ = Conic.finitelyGeneratedCone (R := ℝ) (fun j i ↦ (raysQ j i : ℝ)) := by
          exact
            (Matrix.coe_columnCone_eq_hull_range
              (fun j : Fin q ↦ fun i : Fin n ↦ (raysQ j i : ℝ))).symm
    _ = Conic.finitelyGeneratedCone (R := ℝ) (fun j i ↦ (rays j i : ℝ)) := by
          simpa [rays] using
            (common_denominator_scaled_rays_eq_cone raysQ).symm

/-- The recession cone of a
nonempty rational polyhedron has a finite family of integral generators. -/
theorem is_rational_polyhedron.exists_integral_recession_generators
    (P : Set (Fin n → ℝ)) (hP : is_rational_polyhedron P) (hPne : P.Nonempty) :
    ∃ q : ℕ, ∃ rays : Fin q → Fin n → ℤ,
      recessionCone ℝ P =
        Conic.finitelyGeneratedCone (R := ℝ) (fun j i ↦ (rays j i : ℝ)) := by
  rcases hP with ⟨m, A, b, rfl⟩
  exact primal_feasible_region.exists_integral_recession_generators
    A (fun i ↦ (b i : ℝ)) hPne

/-- Once the recession dimension is not smaller than the polyhedron
dimension, the recession span fills the affine direction. -/
private lemma recessionSpan_eq_affineSpanDirection_of_not_dim_lt
    (P : Set (Fin n → ℝ))
    (hP_nonempty : P.Nonempty)
    (hP_rational : is_rational_polyhedron P)
    (h_not_lt : ¬ recessionConeDim P < polyhedronDim P) :
    Submodule.span ℝ (recessionCone ℝ P) = (affineSpan ℝ P).direction := by
  rcases hP_rational with ⟨m, A, b, hP_eq⟩
  have hle :
      Submodule.span ℝ (recessionCone ℝ P) ≤ (affineSpan ℝ P).direction := by
    rw [Submodule.span_le]
    intro r hr
    have hr' :
        r ∈ recessionCone ℝ
          (primal_feasible_region (A.map (Rat.castHom ℝ)) (fun i ↦ (b i : ℝ))) := by
      simpa [hP_eq] using! hr
    have hdir' :
        r ∈
          (affineSpan ℝ
            (primal_feasible_region (A.map (Rat.castHom ℝ)) (fun i ↦ (b i : ℝ)))).direction :=
      recessionCone_subset_affineSpan_direction
        (A.map (Rat.castHom ℝ))
        (fun i ↦ (b i : ℝ))
        (by simpa [hP_eq] using! hP_nonempty)
        hr'
    -- The pointwise recession inclusion gives containment of the span.
    simpa [hP_eq] using! hdir'
  have hrec_le_poly : recessionConeDim P ≤ polyhedronDim P := by
    simpa [recessionConeDim, polyhedronDim] using (Submodule.finrank_mono hle)
  have hpoly_le_rec : polyhedronDim P ≤ recessionConeDim P :=
    Nat.not_lt.mp h_not_lt
  have hdim_eq : recessionConeDim P = polyhedronDim P :=
    le_antisymm hrec_le_poly hpoly_le_rec
  -- Equal finite-dimensional subspaces coincide once the recession span is known to be contained.
  exact
    Submodule.eq_of_le_of_finrank_eq hle <|
      by simpa [recessionConeDim, polyhedronDim] using hdim_eq

/-- Subtracting an integral linear combination of integral rays from an
integer vector stays in `ℤ^n`. -/
private lemma integerVectors_sub_intLinearCombination_of_mem
    {q : ℕ}
    {y : Fin n → ℝ}
    (hy : y ∈ ℤ^n)
    (rays : Fin q → Fin n → ℤ)
    (a : Fin q → ℤ) :
    (fun i ↦ y i - ∑ j, (a j : ℝ) * (rays j i : ℝ)) ∈ ℤ^n := by
  rcases (mem_integerVectors_iff (x := y)).1 hy with ⟨z, hz⟩
  refine
    (mem_integerVectors_iff
      (x := fun i ↦ y i - ∑ j, (a j : ℝ) * (rays j i : ℝ))).2 ?_
  refine ⟨fun i ↦ z i - ∑ j, a j * rays j i, ?_⟩
  -- Rewrite both sides coordinatewise using the integer witness for `y`.
  ext i
  simp [hz, sub_eq_add_neg, mul_comm]

/-- Subtracting the floor part of a ray combination leaves the base point
plus the `Int.fract` ray combination. -/
private lemma sub_floorRayCombination_eq_add_fractCombination
    {q : ℕ}
    {z y : Fin n → ℝ}
    (rays : Fin q → Fin n → ℤ)
    (μ : Fin q → ℝ)
    (hy_repr : y = z + ∑ j, μ j • (fun i ↦ (rays j i : ℝ))) :
    (fun i ↦ y i - ∑ j, (Int.floor (μ j) : ℝ) * (rays j i : ℝ)) =
      z + ∑ j, Int.fract (μ j) • (fun i ↦ (rays j i : ℝ)) := by
  ext i
  have hyi :
      y i = z i + ∑ j, μ j * (rays j i : ℝ) := by
    -- Rewrite the vector identity coordinatewise before separating floor and fractional parts.
    have hyi' := congrFun hy_repr i
    simpa [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul] using hyi'
  have hsplit :
      (∑ j, μ j * (rays j i : ℝ)) -
          ∑ j, (Int.floor (μ j) : ℝ) * (rays j i : ℝ) =
        ∑ j, Int.fract (μ j) * (rays j i : ℝ) := by
    -- Split each coefficient into its integer floor and fractional remainder.
    calc
      (∑ j, μ j * (rays j i : ℝ)) -
          ∑ j, (Int.floor (μ j) : ℝ) * (rays j i : ℝ) =
        ∑ j, (μ j * (rays j i : ℝ) - (Int.floor (μ j) : ℝ) * (rays j i : ℝ)) := by
          rw [← Finset.sum_sub_distrib]
      _ = ∑ j, ((μ j - (Int.floor (μ j) : ℝ)) * (rays j i : ℝ)) := by
          refine Finset.sum_congr rfl ?_
          intro j hj
          ring
      _ = ∑ j, Int.fract (μ j) * (rays j i : ℝ) := by
          refine Finset.sum_congr rfl ?_
          intro j hj
          rw [Int.self_sub_floor]
  -- Express the corrected point using only fractional coefficients.
  calc
    y i - ∑ j, (Int.floor (μ j) : ℝ) * (rays j i : ℝ) =
        z i + ((∑ j, μ j * (rays j i : ℝ)) -
          ∑ j, (Int.floor (μ j) : ℝ) * (rays j i : ℝ)) := by
          rw [hyi]
          ring
    _ = z i + ∑ j, Int.fract (μ j) * (rays j i : ℝ) := by rw [hsplit]
    _ = (z + ∑ j, Int.fract (μ j) • (fun k ↦ (rays j k : ℝ))) i := by
          simp [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]

/-- The `Int.fract` combination of integral recession generators still lies
in the recession cone once the cone is identified with their finitely generated cone. -/
private lemma fractCombination_mem_recessionCone_of_eq_finitelyGeneratedCone
    {q : ℕ}
    {P : Set (Fin n → ℝ)}
    (rays : Fin q → Fin n → ℤ)
    (μ : Fin q → ℝ)
    (hrec :
      recessionCone ℝ P =
        Conic.finitelyGeneratedCone (R := ℝ) (fun j : Fin q ↦ fun i : Fin n ↦ (rays j i : ℝ))) :
    (∑ j, Int.fract (μ j) • (fun i ↦ (rays j i : ℝ))) ∈ recessionCone ℝ P := by
  -- Cross the cone equality once, then use the canonical coefficient witness `Int.fract ∘ μ`.
  rw [hrec]
  refine PointedCone.mem_hull_range_iff_exists_nonneg_sum.mpr ?_
  refine ⟨fun j ↦ Int.fract (μ j), ?_, rfl⟩
  intro j
  exact Int.fract_nonneg (μ j)

/-- The floor-corrected affine witness remains feasible because its
fractional remainder is a recession direction. -/
private lemma floorCorrectedPoint_mem_of_mem_recessionGenerators
    {q : ℕ}
    {P : Set (Fin n → ℝ)}
    {z y : Fin n → ℝ}
    (hz : z ∈ P)
    (rays : Fin q → Fin n → ℤ)
    (μ : Fin q → ℝ)
    (hrec :
      recessionCone ℝ P =
        Conic.finitelyGeneratedCone (R := ℝ) (fun j : Fin q ↦ fun i : Fin n ↦ (rays j i : ℝ)))
    (hy_repr : y = z + ∑ j, μ j • (fun i ↦ (rays j i : ℝ))) :
    (fun i ↦ y i - ∑ j, (Int.floor (μ j) : ℝ) * (rays j i : ℝ)) ∈ P := by
  have hfract_mem :
      (∑ j, Int.fract (μ j) • (fun i ↦ (rays j i : ℝ))) ∈ recessionCone ℝ P :=
    fractCombination_mem_recessionCone_of_eq_finitelyGeneratedCone rays μ hrec
  rw [mem_recessionCone_iff] at hfract_mem
  -- The normalized floor-corrected point is exactly one nonnegative step along a recession ray.
  rw [sub_floorRayCombination_eq_add_fractCombination rays μ hy_repr]
  simpa using hfract_mem hz 1 zero_le_one

/-- A nonempty rational polyhedron has a nonempty integer hull if its affine span
contains an integer point and its recession dimension is at least its affine dimension. -/
theorem IntegerHull.nonempty_of_affineInteger_of_not_dim_lt
    (P : Set (Fin n → ℝ))
    (hP_nonempty : P.Nonempty)
    (hP_rational : is_rational_polyhedron P)
    (h_affine_integer :
      ((affineSpan ℝ P : Set (Fin n → ℝ)) ∩ ℤ^n).Nonempty)
    (h_not_lt : ¬ recessionConeDim P < polyhedronDim P) :
    (IntegerHull.hull P).Nonempty := by
  rcases hP_nonempty with ⟨z, hzP⟩
  have hP_nonempty' : P.Nonempty := ⟨z, hzP⟩
  rcases h_affine_integer with ⟨y, hy_aff, hy_int⟩
  rcases is_rational_polyhedron.exists_integral_recession_generators P hP_rational hP_nonempty' with
    ⟨q, rays, hrec⟩
  let rayReal : Fin q → Fin n → ℝ := fun j i ↦ (rays j i : ℝ)
  have hspan_eq :
      Submodule.span ℝ (recessionCone ℝ P) = (affineSpan ℝ P).direction :=
    recessionSpan_eq_affineSpanDirection_of_not_dim_lt P hP_nonempty' hP_rational h_not_lt
  have hz_aff : z ∈ affineSpan ℝ P := mem_affineSpan ℝ hzP
  have hy_dir : y - z ∈ (affineSpan ℝ P).direction :=
    AffineSubspace.vsub_mem_direction hy_aff hz_aff
  have hdir_span :
      (affineSpan ℝ P).direction = Submodule.span ℝ (Set.range rayReal) := by
    -- Replace the affine direction by the span of the integral recession generators.
    calc
      (affineSpan ℝ P).direction = Submodule.span ℝ (recessionCone ℝ P) := hspan_eq.symm
      _ = Submodule.span ℝ (Conic.finitelyGeneratedCone (R := ℝ) rayReal) := by
            rw [hrec]
      _ = Submodule.span ℝ (Set.range rayReal) :=
            Submodule.span_span_of_tower {a : ℝ // 0 ≤ a} ℝ (Set.range rayReal)
  have hy_span : y - z ∈ Submodule.span ℝ (Set.range rayReal) := by
    rw [← hdir_span]
    exact hy_dir
  obtain ⟨μ, hμ_repr⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hy_span
  have hy_repr : y = z + ∑ j, μ j • rayReal j := by
    -- Rewrite the affine-span witness into the single stable spelling used by the floor helper.
    have hμ_repr' : y - z = ∑ j, μ j • rayReal j := by
      simpa using hμ_repr.symm
    have hy_add : y = (∑ j, μ j • rayReal j) + z := (sub_eq_iff_eq_add).1 hμ_repr'
    calc
      y = (∑ j, μ j • rayReal j) + z := hy_add
      _ = z + ∑ j, μ j • rayReal j := by
            rw [add_comm]
  let xFloor : Fin n → ℝ :=
    fun i ↦ y i - ∑ j, (Int.floor (μ j) : ℝ) * (rays j i : ℝ)
  have hxFloor_mem_P : xFloor ∈ P := by
    -- The floor-corrected point is feasible because only the fractional ray combination remains.
    exact floorCorrectedPoint_mem_of_mem_recessionGenerators hzP rays μ hrec hy_repr
  have hxFloor_mem_int : xFloor ∈ ℤ^n := by
    -- Integrality is preserved after subtracting the integer floor combination of integral rays.
    exact integerVectors_sub_intLinearCombination_of_mem hy_int rays (fun j ↦ Int.floor (μ j))
  have hxFloor_mem_pure : xFloor ∈ IntegerHull.points P := by
    -- Feasibility and integrality combine into membership in the pure-integer point set.
    rw [IntegerHull.mem_points_iff]
    exact ⟨hxFloor_mem_P, hxFloor_mem_int⟩
  have hxFloor_mem_hull : xFloor ∈ IntegerHull.hull P := by
    -- Any pure-integer point belongs to the convex hull of all pure-integer points.
    change xFloor ∈ convexHull ℝ (IntegerHull.points P)
    exact subset_convexHull ℝ (IntegerHull.points P) hxFloor_mem_pure
  exact ⟨xFloor, hxFloor_mem_hull⟩

/-- For a nonempty rational polyhedron whose affine span contains an integer point,
an empty integer hull forces the recession dimension to be strictly smaller than
the affine dimension. -/
theorem IntegerHull.recessionDim_lt_affineDim_of_empty
    (P : Set (Fin n → ℝ))
    (hP_nonempty : P.Nonempty)
    (hP_rational : is_rational_polyhedron P)
    (h_affine_integer :
      ((affineSpan ℝ P : Set (Fin n → ℝ)) ∩ ℤ^n).Nonempty)
    (hPI_empty : IntegerHull.hull P = ∅) :
    recessionConeDim P < polyhedronDim P := by
  by_contra h_not_lt
  rcases IntegerHull.nonempty_of_affineInteger_of_not_dim_lt
      P hP_nonempty hP_rational h_affine_integer h_not_lt with
    ⟨x, hx⟩
  rw [hPI_empty] at hx
  exact hx

/-- Recession directions of a
nonempty rational polyhedron remain recession directions of its integer hull. -/
theorem is_rational_polyhedron.recessionCone_subset_integerHull
    (P : Set (Fin n → ℝ)) (hP : is_rational_polyhedron P) (hPne : P.Nonempty) :
    recessionCone ℝ P ⊆ recessionCone ℝ (convexHull ℝ (P ∩ ℤ^n)) := by
  rcases is_rational_polyhedron.exists_integral_recession_generators P hP hPne with ⟨q, rays, hrec⟩
  rw [hrec]
  refine finitelyGeneratedCone_subset_recessionCone ?_
  intro j
  have hjP : (fun i ↦ (rays j i : ℝ)) ∈ recessionCone ℝ P := by
    rw [hrec]
    exact Conic.subset_cone (Set.range fun j i ↦ (rays j i : ℝ)) (Set.mem_range_self j)
  apply mem_recessionCone_convexHull_of_natTranslate
  intro x hx m
  constructor
  · -- Feasibility follows from the original recession direction.
    exact (mem_recessionCone_iff.mp hjP) hx.1 m (Nat.cast_nonneg _)
  · -- Integrality is stable under a natural multiple of an integral ray.
    exact
      integerVectors_add_nat_smul_of_integral hx.2 (rays j) m

/-- The rank of the lineality space
used in the quotient decomposition. -/
private noncomputable abbrev linealityRank (P : Set (Fin n → ℝ)) : ℕ :=
  Module.finrank ℝ (linealitySubmodule ℝ P)

/-- A set meets every minimal face
of a polyhedron. -/
private def meetsEveryMinimalFace
    (P X : Set (Fin n → ℝ)) : Prop :=
  ∀ F, IsMinimalFaceOf ℝ P F → ∃ x, x ∈ X ∧ x ∈ F

/-- A set meets every relevant
one-dimensional enlargement of the lineality space in the recession cone. -/
private def meetsEverySuccessorRecessionFace
    (P Y : Set (Fin n → ℝ)) : Prop :=
  ∀ R, IsExposed ℝ (recessionCone ℝ P) R →
    Module.finrank ℝ (affineSpan ℝ R).direction = linealityRank P + 1 →
      ∃ y, y ∈ Y ∧ y ∈ R ∧ y ∉ linealitySpace ℝ P

/-- A relevant exposed recession
face contains a direction outside the ambient lineality space. -/
private lemma exposedRecessionFace_exists_not_mem_lineality
    (P R : Set (Fin n → ℝ))
    (hdim : Module.finrank ℝ (affineSpan ℝ R).direction = linealityRank P + 1) :
    ∃ z, z ∈ R ∧ z ∉ linealitySpace ℝ P := by
  -- A face contained in lineality cannot have dimension one larger than lineality.
  have hRne : R.Nonempty := by
    by_contra hempty
    have hzero : Module.finrank ℝ (affineSpan ℝ R).direction = 0 := by
      simp [Set.not_nonempty_iff_eq_empty.mp hempty]
    omega
  by_contra hnone
  have hsubset : R ⊆ linealitySpace ℝ P := by
    intro z hz
    by_contra hznot
    exact hnone ⟨z, hz, hznot⟩
  have haffine : affineSpan ℝ R ≤ affineSpan ℝ (linealitySpace ℝ P) :=
    affineSpan_mono ℝ hsubset
  have hdir : (affineSpan ℝ R).direction ≤ linealitySubmodule ℝ P := by
    have hdirBridge := AffineSubspace.direction_le haffine
    have haffineLineality :
        affineSpan ℝ (linealitySpace ℝ P) = (linealitySubmodule ℝ P).toAffineSubspace := by
      rw [show linealitySpace ℝ P = (linealitySubmodule ℝ P : Set (Fin n → ℝ)) from
        (coe_linealitySubmodule P).symm]
      exact AffineSubspace.affineSpan_coe (k := ℝ) (linealitySubmodule ℝ P).toAffineSubspace
    rw [haffineLineality, Submodule.toAffineSubspace_direction] at hdirBridge
    exact hdirBridge
  have hrank :
      Module.finrank ℝ (affineSpan ℝ R).direction ≤ linealityRank P := by
    simpa [linealityRank] using Submodule.finrank_mono hdir
  omega

/-- After quotienting by lineality,
minimal-face and recession-face coverage control the pointed polyhedron. -/
private lemma linealityQuotientImage_subset_of_generatorCoverage
    (P X Y : Set (Fin n → ℝ))
    (hPpoly : is_polyhedron P) (hPne : P.Nonempty)
    (hXfaces : meetsEveryMinimalFace P X)
    (hYfaces : meetsEverySuccessorRecessionFace P Y) :
    linealityQuotientCoordinateMap P '' P ⊆
      convexHull ℝ (linealityQuotientCoordinateMap P '' X) +
        Conic.cone ℝ (linealityQuotientCoordinateMap P '' Y) := by
  -- Quotient by lineality, then cover the pointed quotient by its vertices and extreme rays.
  let π := linealityQuotientCoordinateMap P
  let Q : Set (Fin (Module.finrank ℝ ((Fin n → ℝ) ⧸ linealitySubmodule ℝ P)) → ℝ) := π '' P
  have hQne : Q.Nonempty := hPne.image π
  have hQpoly : is_polyhedron Q := linearImage_isPolyhedron_of_polyhedron π P hPpoly
  have hQrec : recessionCone ℝ Q = π '' recessionCone ℝ P :=
    recessionCone_linearImage_eq_image_recessionCone_of_polyhedron π P hPpoly hPne
  have hImagePointed : is_pointed ℝ (π '' recessionCone ℝ P) :=
    linealityQuotientCoordinateImage_recessionCone_pointed P
  have hQpointed : is_pointed ℝ Q := by
    rw [is_pointed_iff_eq_zero_of_mem_linealitySpace] at hImagePointed ⊢
    intro d hd
    apply hImagePointed d
    rw [← hQrec, linealitySpace_recessionCone_eq]
    exact hd
  have hImagePolyhedral : is_polyhedral_cone (π '' recessionCone ℝ P) := by
    have hrecPolyhedral := recessionCone_isPolyhedral_of_polyhedron_nonempty Q hQpoly hQne
    rwa [hQrec] at hrecPolyhedral
  have hdecomp :=
    pointedPolyhedron_subset_convexHull_extremePoints_add_cone_extremeRays
      Q hQne hQpoly hQpointed
  have hvertices : Q.extremePoints ℝ ⊆ π '' X := by
    intro q hq
    let F : Set (Fin n → ℝ) := P ∩ π ⁻¹' ({q} : Set _)
    have hF : IsMinimalFaceOf ℝ P F :=
      linealityQuotientExtremePointFiber_isMinimalFace P hq
    obtain ⟨x, hxX, hxF⟩ := hXfaces F hF
    have hπx : π x = q := by
      simpa [F, π] using hxF.2
    exact ⟨x, hxX, hπx⟩
  have hrays :
      {d | IsExtremeRayOfCone (recessionCone ℝ Q) d} ⊆ Conic.cone ℝ (π '' Y) := by
    intro d hd
    have hdImage : IsExtremeRayOfCone (π '' recessionCone ℝ P) d := by
      rwa [← hQrec]
    have hfiber :=
      linealityQuotientExtremeRayFiber_isExposed_finrank
        P hImagePolyhedral hImagePointed hdImage
    have hfiberDim :
        Module.finrank ℝ
            (affineSpan ℝ (recessionCone ℝ P ∩ π ⁻¹' Conic.ray ℝ d)).direction =
          linealityRank P + 1 := by
      exact hfiber.2
    obtain ⟨y, hyY, hyFiber, hyNot⟩ :=
      hYfaces (recessionCone ℝ P ∩ π ⁻¹' Conic.ray ℝ d) hfiber.1 hfiberDim
    rcases Conic.mem_ray_iff.mp hyFiber.2 with ⟨μ, hμ, hπy⟩
    have hμpos : 0 < μ := by
      apply lt_of_le_of_ne hμ
      intro hμzero
      have hπyzero : π y = 0 := by
        rw [hπy, ← hμzero, zero_smul]
      apply hyNot
      apply mem_linealitySubmodule_iff.mp
      rw [← linealityQuotientCoordinateMap_ker P, LinearMap.mem_ker]
      exact hπyzero
    have hπycone : π y ∈ Conic.cone ℝ (π '' Y) := Conic.subset_cone _ ⟨y, hyY, rfl⟩
    have hscaled : μ⁻¹ • π y ∈ Conic.cone ℝ (π '' Y) :=
      Conic.cone_smul_mem hπycone (inv_nonneg.mpr hμpos.le)
    have hscale : μ⁻¹ • π y = d := by
      rw [hπy, smul_smul, inv_mul_cancel₀ hμpos.ne', one_smul]
    rwa [hscale] at hscaled
  intro q hq
  rcases hdecomp hq with ⟨u, hu, v, hv, huv⟩
  exact Set.mem_add.mpr
    ⟨u, convexHull_mono hvertices hu, v, Conic.cone_min hrays hv, huv⟩

/-- Covered vertex and recession
generators give the required Minkowski decomposition inclusion. -/
private lemma polyhedron_subset_convexHull_add_cone_add_lineality
    (P X Y : Set (Fin n → ℝ))
    (hPpoly : is_polyhedron P) (hPne : P.Nonempty)
    (hYrec : Y ⊆ recessionCone ℝ P)
    (hXfaces : meetsEveryMinimalFace P X)
    (hYfaces : meetsEverySuccessorRecessionFace P Y) :
    P ⊆ convexHull ℝ X + Conic.cone ℝ Y + linealitySpace ℝ P := by
  -- Lift the quotient decomposition and record the lost kernel component as lineality.
  rcases hPpoly with ⟨m, A, b, rfl⟩
  intro x hx
  let π := linealityQuotientCoordinateMap (primal_feasible_region A b)
  have hxq : π x ∈ convexHull ℝ (π '' X) + Conic.cone ℝ (π '' Y) :=
    linealityQuotientImage_subset_of_generatorCoverage
      (primal_feasible_region A b) X Y ⟨m, A, b, rfl⟩ hPne hXfaces hYfaces
      ⟨x, hx, rfl⟩
  rcases Set.mem_add.mp hxq with ⟨u, hu, v, hv, huv⟩
  have hvImage : v ∈ π '' recessionCone ℝ (primal_feasible_region A b) :=
    mem_linealityQuotientCoordinateImage_recessionCone_of_mem_coneImage
      (primal_feasible_region A b) Y hYrec hv
  rcases hvImage with ⟨d, hdrec, hdmap⟩
  have hxdMap : π (x - d) ∈ convexHull ℝ (π '' X) := by
    have hmap : π (x - d) = u := by
      calc
        π (x - d) = π x - π d := by simp [π]
        _ = (u + v) - v := by rw [← huv, hdmap]
        _ = u := by abel
    simpa [hmap] using hu
  have hxd : x - d ∈ convexHull ℝ X + linealitySpace ℝ (primal_feasible_region A b) :=
    mem_convexHull_add_lineality_of_quotient_mem
      (primal_feasible_region A b) X hxdMap
  have hd : d ∈ Conic.cone ℝ Y + linealitySpace ℝ (primal_feasible_region A b) := by
    have hdCone :
        linealityQuotientCoordinateMap (primal_feasible_region A b) d ∈
          Conic.cone ℝ (linealityQuotientCoordinateMap (primal_feasible_region A b) '' Y) := by
      rw [hdmap]
      exact hv
    exact mem_cone_add_lineality_of_quotient_mem
      (primal_feasible_region A b) Y hdrec hdCone
  rcases Set.mem_add.mp hxd with ⟨c, hc, l₁, hl₁, hxdEq⟩
  rcases Set.mem_add.mp hd with ⟨k, hk, l₂, hl₂, hdEq⟩
  have hl : l₁ + l₂ ∈ linealitySpace ℝ (primal_feasible_region A b) := by
    rw [← mem_linealitySubmodule_iff] at hl₁ hl₂ ⊢
    exact add_mem hl₁ hl₂
  refine Set.mem_add.mpr ⟨c + k, Set.mem_add.mpr ⟨c, hc, k, hk, rfl⟩,
    l₁ + l₂, hl, ?_⟩
  calc
    (c + k) + (l₁ + l₂) = (c + l₁) + (k + l₂) := by abel
    _ = (x - d) + d := by rw [← hxdEq, ← hdEq]
    _ = x := by abel

/-- Taking conic combinations
preserves inclusion in a recession cone. -/
private lemma cone_subset_recessionCone_of_subset
    (Q Y : Set (Fin n → ℝ)) (hY : Y ⊆ recessionCone ℝ Q) :
    Conic.cone ℝ Y ⊆ recessionCone ℝ Q := by
  intro d hd
  rcases Conic.mem_cone_iff.mp hd with ⟨q, rays, hrays, hcomb⟩
  -- The recession cone's pointed-cone structure absorbs the finite conic combination.
  change d ∈ (recessionPointedCone ℝ Q : Set (Fin n → ℝ))
  exact Conic.PointedCone.conicCombination_mem (fun j ↦ hY (hrays j)) hcomb

/-- Lineality directions are
recession directions. -/
private lemma linealitySpace_subset_recessionCone
    (P : Set (Fin n → ℝ)) : linealitySpace ℝ P ⊆ recessionCone ℝ P := by
  -- Forget the negative-time half of the lineality condition.
  intro d hd
  rw [mem_linealitySpace_iff] at hd
  rw [mem_recessionCone_iff]
  intro x hx a _
  exact hd hx a

/-- Adding two recession
directions to a point preserves membership in the underlying set. -/
private lemma add_add_mem_of_mem_recessionCone
    (Q : Set (Fin n → ℝ)) {q d l : Fin n → ℝ}
    (hq : q ∈ Q) (hd : d ∈ recessionCone ℝ Q) (hl : l ∈ recessionCone ℝ Q) :
    q + d + l ∈ Q := by
  -- Apply the recession property successively to the two directions.
  have hqd : q + d ∈ Q := by
    have hstep := (mem_recessionCone_iff.mp hd) hq 1 zero_le_one
    simpa using hstep
  have hqdl := (mem_recessionCone_iff.mp hl) hqd 1 zero_le_one
  simpa using hqdl

/-- If a subset of a rational polyhedron is nonempty and stable under natural multiples
of integral recession directions, its convex hull inherits every recession direction
of the polyhedron. -/
private lemma recessionCone_subset_convexHull_of_intTranslations
    {k : ℕ} (Q X : Set (Fin k → ℝ))
    (hQ : is_rational_polyhedron Q) (hXne : X.Nonempty) (hXQ : X ⊆ Q)
    (htranslate : ∀ x ∈ X, ∀ z : Fin k → ℤ,
      (fun i ↦ (z i : ℝ)) ∈ recessionCone ℝ Q →
        ∀ a : ℕ, x + (a : ℝ) • (fun i ↦ (z i : ℝ)) ∈ X) :
    recessionCone ℝ Q ⊆ recessionCone ℝ (convexHull ℝ X) := by
  -- Generate the rational recession cone by integral rays and treat each ray separately.
  have hQne : Q.Nonempty := by
    rcases hXne with ⟨x, hx⟩
    exact ⟨x, hXQ hx⟩
  rcases is_rational_polyhedron.exists_integral_recession_generators Q hQ hQne with ⟨q, rays, hrec⟩
  rw [hrec]
  refine finitelyGeneratedCone_subset_recessionCone ?_
  intro j
  have hjQ : (fun i ↦ (rays j i : ℝ)) ∈ recessionCone ℝ Q := by
    rw [hrec]
    exact Conic.subset_cone (Set.range fun j i ↦ (rays j i : ℝ)) (Set.mem_range_self j)
  exact mem_recessionCone_convexHull_of_natTranslate X (htranslate · · (rays j) hjQ)

/-- A rational polyhedron equals the convex hull of any subset that meets each minimal
face and is stable under translation by natural multiples of integral recession
directions. -/
theorem is_rational_polyhedron.eq_convexHull_of_intTranslations
    {k : ℕ} (Q X : Set (Fin k → ℝ))
    (hQ : is_rational_polyhedron Q) (hXQ : X ⊆ Q)
    (hfaces : ∀ F, IsMinimalFaceOf ℝ Q F → ∃ x, x ∈ X ∧ x ∈ F)
    (htranslate : ∀ x ∈ X, ∀ z : Fin k → ℤ,
      (fun i ↦ (z i : ℝ)) ∈ recessionCone ℝ Q →
        ∀ a : ℕ, x + (a : ℝ) • (fun i ↦ (z i : ℝ)) ∈ X) :
    Q = convexHull ℝ X := by
  -- The nonempty case combines generator coverage with integral recession stability.
  by_cases hQne : Q.Nonempty
  · rcases hQ with ⟨m, A, b, hQeq⟩
    have hQpoly : is_polyhedron Q :=
      ⟨m, A.map (Rat.castHom ℝ), (fun i ↦ (b i : ℝ)), hQeq⟩
    have hQconvex : Convex ℝ Q := by
      rw [hQeq]
      exact convex_primal_feasible_region _ _
    have hrecessionFaces : meetsEverySuccessorRecessionFace Q (recessionCone ℝ Q) := by
      intro R hR hdim
      obtain ⟨y, hyR, hyNot⟩ :=
        exposedRecessionFace_exists_not_mem_lineality Q R hdim
      exact ⟨y, hR.subset hyR, hyR, hyNot⟩
    have hdecomp :
        Q ⊆ convexHull ℝ X + Conic.cone ℝ (recessionCone ℝ Q) + linealitySpace ℝ Q :=
      polyhedron_subset_convexHull_add_cone_add_lineality
        Q X (recessionCone ℝ Q) hQpoly hQne (fun _ h ↦ h) hfaces hrecessionFaces
    obtain ⟨q, hqQ⟩ := hQne
    have hqDecomp : q ∈ convexHull ℝ X + Conic.cone ℝ (recessionCone ℝ Q) + linealitySpace ℝ Q :=
      hdecomp hqQ
    rcases Set.mem_add.mp hqDecomp with ⟨u, hu, _, _, _⟩
    rcases Set.mem_add.mp hu with ⟨x, hxHull, _, _, _⟩
    have hXne : X.Nonempty := convexHull_nonempty_iff.mp ⟨x, hxHull⟩
    have hrec : recessionCone ℝ Q ⊆ recessionCone ℝ (convexHull ℝ X) :=
      recessionCone_subset_convexHull_of_intTranslations
        Q X ⟨m, A, b, hQeq⟩ hXne hXQ htranslate
    have hconeRec : Conic.cone ℝ (recessionCone ℝ Q) ⊆ recessionCone ℝ (convexHull ℝ X) :=
      cone_subset_recessionCone_of_subset _ _ hrec
    have hlinealityRec : linealitySpace ℝ Q ⊆ recessionCone ℝ (convexHull ℝ X) :=
      fun _ hl ↦ hrec (linealitySpace_subset_recessionCone Q hl)
    apply Set.Subset.antisymm
    · intro x hxQ
      rcases Set.mem_add.mp (hdecomp hxQ) with ⟨u, hu, l, hl, rfl⟩
      rcases Set.mem_add.mp hu with ⟨q, hq, d, hd, rfl⟩
      exact add_add_mem_of_mem_recessionCone
        (convexHull ℝ X) hq (hconeRec hd) (hlinealityRec hl)
    · exact convexHull_min hXQ hQconvex
  · have hQempty : Q = ∅ := Set.not_nonempty_iff_eq_empty.mp hQne
    have hXnot : ¬ X.Nonempty := by
      intro hXne
      rcases hXne with ⟨x, hx⟩
      exact hQne ⟨x, hXQ hx⟩
    have hXempty : X = ∅ := Set.not_nonempty_iff_eq_empty.mp hXnot
    simp [hQempty, hXempty]

/-- A rational polyhedron whose
minimal faces all meet its integer points equals the convex hull of those points. -/
private lemma rationalPolyhedron_eq_integerHull_of_meetsMinimalFaces
    (P : Set (Fin n → ℝ)) (hP : is_rational_polyhedron P)
    (hfaces : ∀ F, IsMinimalFaceOf ℝ P F → ∃ x ∈ F, x ∈ ℤ^n) :
    P = convexHull ℝ (P ∩ ℤ^n) := by
  apply is_rational_polyhedron.eq_convexHull_of_intTranslations P (P ∩ ℤ^n) hP
    Set.inter_subset_left
  · intro F hF
    obtain ⟨x, hxF, hxZ⟩ := hfaces F hF
    exact ⟨x, ⟨hF.isExtreme.subset hxF, hxZ⟩, hxF⟩
  · intro x hx z hz a
    exact ⟨(mem_recessionCone_iff.mp hz) hx.1 a (Nat.cast_nonneg _),
      integerVectors_add_nat_smul_of_integral hx.2 z a⟩

private theorem integerVectors_eq_castRange :
    ℤ^n = Set.range (fun z : Fin n → ℤ ↦ Int.cast ∘ z) := by
  ext x
  simp only [mem_integerVectors_iff, Set.mem_range]
  exact exists_congr fun _ ↦ eq_comm

/-- A rational polyhedron is integral if and only if each minimal face contains an integral
point. -/
theorem rational_polyhedron_is_integral_iff_minimal_faces_contain_integral_point
    (P : Set (Fin n → ℝ)) (hP : is_rational_polyhedron P) :
    ReasLib.Optimization.IntegerProgramming.is_integral P ↔
      ∀ F, IsMinimalFaceOf ℝ P F → ∃ x ∈ F, x ∈ ℤ^n := by
  constructor
  · intro hIntegral F hF
    -- Extremality prevents a convex combination of outside generators from entering the face.
    obtain ⟨q, hqF⟩ := hF.nonempty
    have hIntegral' : P = convexHull ℝ (P ∩ ℤ^n) := by
      simpa only [integerVectors_eq_castRange] using (is_integral_iff.mp hIntegral)
    have hqHull : q ∈ convexHull ℝ (P ∩ ℤ^n) := by
      rw [← hIntegral']
      exact hF.isExtreme.subset hqF
    by_contra hNoIntegral
    have hgeneratorsOutside : P ∩ ℤ^n ⊆ P \ F := by
      intro x hx
      refine ⟨hx.1, ?_⟩
      intro hxF
      exact hNoIntegral ⟨x, hxF, hx.2⟩
    rcases hP with ⟨m, A, b, hP_eq⟩
    have hPconvex : Convex ℝ P := by
      rw [hP_eq]
      exact convex_primal_feasible_region _ _
    have houtside : q ∈ P \ F :=
      convexHull_min hgeneratorsOutside (hF.isExtreme.convex_diff hPconvex) hqHull
    exact houtside.2 hqF
  · intro hfaces
    -- The decomposition inclusion and recession stability identify `P` with its integer hull.
    apply is_integral_iff.mpr
    simpa only [integerVectors_eq_castRange] using
      rationalPolyhedron_eq_integerHull_of_meetsMinimalFaces P hP hfaces

/-- A rational polyhedron is integral if and only if every finite maximum of a linear
objective over it is attained at an integral point. -/
theorem rational_polyhedron_is_integral_iff_maxima_attained_by_integral_points
    (P : Set (Fin n → ℝ)) (hP : is_rational_polyhedron P) :
    ReasLib.Optimization.IntegerProgramming.is_integral P ↔
      ∀ c z,
        IsGreatest ((c ⬝ᵥ ·) '' P) z →
          ∃ x ∈ P ∩ ℤ^n, c ⬝ᵥ x = z := by
  constructor
  · intro hIntegral c z hz
    have hIntegral' : P = convexHull ℝ (P ∩ ℤ^n) := by
      simpa only [integerVectors_eq_castRange] using (is_integral_iff.mp hIntegral)
    have hzHull :
        IsGreatest ((c ⬝ᵥ ·) '' convexHull ℝ (P ∩ ℤ^n)) z := by
      rw [← hIntegral']
      exact hz
    have hzIntegerPoints : IsGreatest ((c ⬝ᵥ ·) '' (P ∩ ℤ^n)) z :=
      (dotProduct_isGreatest_image_convexHull_iff z).mpr hzHull
    rcases hzIntegerPoints.1 with ⟨x, hx, hxValue⟩
    -- The generator attaining the hull maximum is the required integral feasible point.
    exact ⟨x, hx, hxValue⟩
  · intro hmaxima
    -- Expose each minimal face by a linear functional and apply the attainment hypothesis.
    apply (rational_polyhedron_is_integral_iff_minimal_faces_contain_integral_point P hP).mpr
    intro F hF
    rcases hP with ⟨m, A, b, hP_eq⟩
    have hFpoly :
        IsMinimalFaceOf ℝ
          (primal_feasible_region (A.map (Rat.castHom ℝ)) (fun i ↦ (b i : ℝ))) F := by
      rw [hP_eq] at hF
      exact hF
    have hFexposed : IsExposed ℝ P F := by
      rw [hP_eq]
      exact minimal_face_isExposed_of_polyhedron
        (A.map (Rat.castHom ℝ)) (fun i ↦ (b i : ℝ)) F hFpoly
    obtain ⟨xF, hxF⟩ := hF.nonempty
    obtain ⟨l, hF_eq⟩ := hFexposed ⟨xF, hxF⟩
    obtain ⟨c, hc⟩ := strongDual_eq_dotProduct_fin l
    have hxFmax : IsGreatest ((c ⬝ᵥ ·) '' P) (c ⬝ᵥ xF) := by
      refine ⟨⟨xF, hF.isExtreme.subset hxF, rfl⟩, ?_⟩
      rintro z ⟨y, hyP, rfl⟩
      have hxF' :
          xF ∈ {x : Fin n → ℝ | x ∈ P ∧ ∀ y ∈ P, l y ≤ l x} := by
        rw [← hF_eq]
        exact hxF
      calc
        c ⬝ᵥ y = l y := (hc y).symm
        _ ≤ l xF := hxF'.2 y hyP
        _ = c ⬝ᵥ xF := hc xF
    obtain ⟨x, hxInteger, hxValue⟩ := hmaxima c (c ⬝ᵥ xF) hxFmax
    refine ⟨x, ?_, hxInteger.2⟩
    rw [hF_eq]
    refine ⟨hxInteger.1, ?_⟩
    intro y hyP
    have hyBound : c ⬝ᵥ y ≤ c ⬝ᵥ xF := hxFmax.2 ⟨y, hyP, rfl⟩
    calc
      l y = c ⬝ᵥ y := hc y
      _ ≤ c ⬝ᵥ xF := hyBound
      _ = c ⬝ᵥ x := hxValue.symm
      _ = l x := (hc x).symm

/-- A minimal face of a rational
polyhedron is the solution set of rational rows which are valid inequalities on the polyhedron. -/
private lemma rationalMinimalFace_eq_validRationalSystem
    (P : Set (Fin n → ℝ)) (hP : is_rational_polyhedron P)
    {F : Set (Fin n → ℝ)} (hF : IsMinimalFaceOf ℝ P F) :
    ∃ k : ℕ, ∃ B : Matrix (Fin k) (Fin n) ℚ, ∃ d : Fin k → ℚ,
      F = {x : Fin n → ℝ |
        B.map (Rat.castHom ℝ) *ᵥ x = fun i ↦ (d i : ℝ)} ∧
      (∀ x ∈ P, B.map (Rat.castHom ℝ) *ᵥ x ≤ fun i ↦ (d i : ℝ)) ∧
      B.rank = k := by
  classical
  -- Reindex the active rational rows by a finite standard type.
  rcases hP with ⟨m, A, b, hP_eq⟩
  have hFpoly :
      IsMinimalFaceOf ℝ
        (primal_feasible_region (A.map (Rat.castHom ℝ)) (fun i ↦ (b i : ℝ))) F := by
    rw [hP_eq] at hF
    exact hF
  have hFexposed :=
    minimal_face_isExposed_of_polyhedron
      (A.map (Rat.castHom ℝ)) (fun i ↦ (b i : ℝ)) F hFpoly
  obtain ⟨I, hFslice, -⟩ :=
    (isMinimalFaceOf_iff_exists_eq_submatrix_solution_set_and_rank
      (A.map (Rat.castHom ℝ)) (fun i ↦ (b i : ℝ)) F hFexposed hF.nonempty).mp hFpoly
  let rows := {i : Fin m // i ∈ I}
  let C : Matrix rows (Fin n) ℚ := A.submatrix Subtype.val id
  obtain ⟨g, hg_mem, hg_span, hg_linear⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq ℚ (Set.range C.row)
  let k := Module.finrank ℚ (Submodule.span ℚ (Set.range C.row))
  have hg_mem_chosen : ∀ i : Fin k, ∃ j : rows, C.row j = g i := by
    intro i
    simpa [k] using hg_mem i
  let chosen : Fin k → rows := fun i ↦ Classical.choose (hg_mem_chosen i)
  have hchosen : ∀ i, C.row (chosen i) = g i := by
    intro i
    exact Classical.choose_spec (hg_mem_chosen i)
  let B : Matrix (Fin k) (Fin n) ℚ := Matrix.of fun i j ↦ C (chosen i) j
  let d : Fin k → ℚ := fun i ↦ b (chosen i).1
  have hBrow : B.row = g := by
    funext i
    exact hchosen i
  have hBrank : B.rank = k := by
    have hBlinear : LinearIndependent ℚ B.row := by
      rw [hBrow]
      exact hg_linear
    simpa using hBlinear.rank_matrix
  obtain ⟨x₀, hx₀F⟩ := hF.nonempty
  have hx₀Slice :
      (A.map (Rat.castHom ℝ)).submatrix
          (Subtype.val : rows → Fin m) id *ᵥ x₀ =
        (fun i ↦ (b i : ℝ)) ∘ (Subtype.val : rows → Fin m) := by
    rw [hFslice] at hx₀F
    exact hx₀F
  refine ⟨k, B, d, ?_, ?_, hBrank⟩
  · ext x
    constructor
    · intro hxF
      have hxSlice :
          (A.map (Rat.castHom ℝ)).submatrix
              (Subtype.val : rows → Fin m) id *ᵥ x =
            (fun i ↦ (b i : ℝ)) ∘ (Subtype.val : rows → Fin m) := by
        rw [hFslice] at hxF
        exact hxF
      funext i
      have hi := congrFun hxSlice (chosen i)
      simpa [B, d, C, rows, Matrix.mulVec, Matrix.map_apply, Matrix.of_apply] using hi
    · intro hx
      have hxSelected : ∀ i,
          (fun j ↦ (g i j : ℝ)) ⬝ᵥ x = (d i : ℝ) := by
        intro i
        have hi := congrFun hx i
        rw [← hchosen i]
        simpa [B, Matrix.row, Matrix.mulVec, Matrix.map_apply, Matrix.of_apply] using hi
      have hx₀Selected : ∀ i,
          (fun j ↦ (g i j : ℝ)) ⬝ᵥ x₀ = (d i : ℝ) := by
        intro i
        have hi := congrFun hx₀Slice (chosen i)
        rw [← hchosen i]
        simpa [d, C, B, rows, Matrix.row, Matrix.mulVec] using hi
      have hann : ∀ v ∈ Submodule.span ℚ (Set.range g),
          (fun j ↦ (v j : ℝ)) ⬝ᵥ (x - x₀) = 0 := by
        intro v hv
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
        · intro v hv
          rcases hv with ⟨i, rfl⟩
          rw [dotProduct_sub, hxSelected i, hx₀Selected i, sub_self]
        · simp
        · intro u v _ _ hu hv
          calc
            (fun j ↦ ((u + v) j : ℝ)) ⬝ᵥ (x - x₀) =
                (fun j ↦ (u j : ℝ)) ⬝ᵥ (x - x₀) +
                  (fun j ↦ (v j : ℝ)) ⬝ᵥ (x - x₀) := by
                    simp only [dotProduct, Pi.add_apply, Rat.cast_add, add_mul,
                      Finset.sum_add_distrib]
            _ = 0 := by rw [hu, hv, add_zero]
        · intro q v _ hv
          calc
            (fun j ↦ ((q • v) j : ℝ)) ⬝ᵥ (x - x₀) =
                (q : ℝ) * ((fun j ↦ (v j : ℝ)) ⬝ᵥ (x - x₀)) := by
                  simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Rat.cast_mul,
                    Finset.mul_sum, mul_assoc]
            _ = 0 := by rw [hv, mul_zero]
      rw [hFslice]
      funext i
      have hrow : C.row i ∈ Submodule.span ℚ (Set.range g) := by
        rw [hg_span]
        exact Submodule.subset_span (Set.mem_range_self i)
      have hzero := hann (C.row i) hrow
      have heq :
          (fun j ↦ (C i j : ℝ)) ⬝ᵥ x =
            (fun j ↦ (C i j : ℝ)) ⬝ᵥ x₀ := by
        rw [dotProduct_sub] at hzero
        exact sub_eq_zero.mp hzero
      have hx₀i := congrFun hx₀Slice i
      simpa [C, rows, Matrix.mulVec] using heq.trans hx₀i
  · intro x hxP
    rw [hP_eq] at hxP
    intro i
    simpa [B, d, C, Matrix.mulVec, Matrix.map_apply, Matrix.of_apply] using hxP (chosen i).1

/-- Append the right-hand side to a
rational matrix row so one denominator clears both simultaneously. -/
private def augmentedRationalRow
    {k : ℕ} (B : Matrix (Fin k) (Fin n) ℚ) (d : Fin k → ℚ)
    (i : Fin k) : Fin (n + 1) → ℚ :=
  Fin.lastCases (d i) (B i)

/-- The cleared augmented row agrees
with denominator scaling on each coefficient. -/
private lemma scaledAugmentedRationalRow_castSucc
    {k : ℕ} (B : Matrix (Fin k) (Fin n) ℚ) (d : Fin k → ℚ)
    (i : Fin k) (j : Fin n) :
    ((common_denominator_scaled_vector (augmentedRationalRow B d i) j.castSucc : ℤ) : ℝ) =
      (rational_vector_common_denominator (augmentedRationalRow B d i) : ℝ) *
        (B i j : ℝ) := by
  -- Specialize the vector denominator identity to an ordinary matrix coordinate.
  have h := congrFun
    (common_denominator_scaled_vector_eq_smul_real (augmentedRationalRow B d i)) j.castSucc
  simpa [augmentedRationalRow] using h

/-- The last coordinate of a cleared
augmented row is the correspondingly scaled right-hand side. -/
private lemma scaledAugmentedRationalRow_last
    {k : ℕ} (B : Matrix (Fin k) (Fin n) ℚ) (d : Fin k → ℚ)
    (i : Fin k) :
    ((common_denominator_scaled_vector (augmentedRationalRow B d i) (Fin.last n) : ℤ) : ℝ) =
      (rational_vector_common_denominator (augmentedRationalRow B d i) : ℝ) *
        (d i : ℝ) := by
  -- Specialize the same identity to the appended right-hand-side coordinate.
  have h := congrFun
    (common_denominator_scaled_vector_eq_smul_real (augmentedRationalRow B d i)) (Fin.last n)
  simpa [augmentedRationalRow] using h

/-- An infeasible full-row-rank
rational equality system has an integral row certificate with a nonintegral right-hand side. -/
private lemma existsIntegralRowCertificate_of_fullRowRank
    {k : ℕ} (B : Matrix (Fin k) (Fin n) ℚ) (d : Fin k → ℚ)
    (hB : B.rank = k)
    (hno : ¬ RationalLinearSystem.hasIntegerSolution B d) :
    ∃ u : Fin k → ℝ,
      u ᵥ* (B.map (Rat.castHom ℝ)) ∈ ℤ^n ∧
        u ⬝ᵥ (fun i ↦ (d i : ℝ)) ∉ Set.range (Int.cast : ℤ → ℝ) :=
  (RationalLinearSystem.integerFarkasLemma B d).mp hno

/-- An infeasible integer equality
system made of valid inequalities yields an attained integral objective with nonintegral value. -/
private lemma existsIntegralObjectiveWithNonintegralMaximum_of_noIntegerSolution
    {k : ℕ} (P : Set (Fin n → ℝ))
    (B : Matrix (Fin k) (Fin n) ℚ) (d : Fin k → ℚ)
    (hB : B.rank = k)
    (hvalid : ∀ x ∈ P,
      B.map (Rat.castHom ℝ) *ᵥ x ≤ fun i ↦ (d i : ℝ))
    (hattain : ∃ x ∈ P,
      B.map (Rat.castHom ℝ) *ᵥ x = fun i ↦ (d i : ℝ))
    (hno : ¬ RationalLinearSystem.hasIntegerSolution B d) :
    ∃ c : Fin n → ℤ, ∃ β : ℝ,
      IsGreatest (((Int.cast ∘ c) ⬝ᵥ ·) '' P) β ∧
        β ∉ Set.range (Int.cast : ℤ → ℝ) := by
  classical
  -- Shift the Farkas multiplier by positive, denominator-cleared valid rows.
  obtain ⟨u, huInteger, huValueNotInteger⟩ :=
    existsIntegralRowCertificate_of_fullRowRank B d hB hno
  obtain ⟨cBase, hcBase⟩ := mem_integerVectors_iff.mp huInteger
  let D : Fin k → ℕ := fun i ↦
    rational_vector_common_denominator (augmentedRationalRow B d i)
  let N : Fin k → ℕ := fun i ↦ Classical.choose (exists_nat_gt (-u i))
  have hNgt : ∀ i, -u i < (N i : ℝ) := by
    intro i
    exact Classical.choose_spec (exists_nat_gt (-u i))
  let w : Fin k → ℝ := fun i ↦ u i + (N i : ℝ) * (D i : ℝ)
  have hw : ∀ i, 0 ≤ w i := by
    intro i
    have hDoneNat : 1 ≤ D i := Nat.one_le_iff_ne_zero.mpr
      (rational_vector_common_denominator_ne_zero (augmentedRationalRow B d i))
    have hDone : (1 : ℝ) ≤ D i := by
      exact_mod_cast hDoneNat
    have hNnonneg : 0 ≤ (N i : ℝ) := Nat.cast_nonneg _
    have hNle : (N i : ℝ) ≤ (N i : ℝ) * (D i : ℝ) := by
      nlinarith
    dsimp [w]
    linarith [hNgt i]
  let scaledRow : Fin k → Fin (n + 1) → ℤ := fun i ↦
    common_denominator_scaled_vector (augmentedRationalRow B d i)
  let c : Fin n → ℤ := fun j ↦
    cBase j + ∑ i, (N i : ℤ) * scaledRow i j.castSucc
  let shift : ℤ := ∑ i, (N i : ℤ) * scaledRow i (Fin.last n)
  have hscaledCoeff : ∀ i j,
      ((scaledRow i j.castSucc : ℤ) : ℝ) = (D i : ℝ) * (B i j : ℝ) := by
    intro i j
    simpa [scaledRow, D] using scaledAugmentedRationalRow_castSucc B d i j
  have hscaledRhs : ∀ i,
      ((scaledRow i (Fin.last n) : ℤ) : ℝ) = (D i : ℝ) * (d i : ℝ) := by
    intro i
    simpa [scaledRow, D] using scaledAugmentedRationalRow_last B d i
  have hc :
      (Int.cast ∘ c : Fin n → ℝ) = w ᵥ* (B.map (Rat.castHom ℝ)) := by
    funext j
    have hcBaseCoord : (cBase j : ℝ) = (u ᵥ* (B.map (Rat.castHom ℝ))) j := by
      exact (congrFun hcBase j).symm
    calc
      (Int.cast ∘ c : Fin n → ℝ) j =
          (cBase j : ℝ) + ∑ i, (N i : ℝ) * (scaledRow i j.castSucc : ℝ) := by
            simp [c]
      _ = (u ᵥ* (B.map (Rat.castHom ℝ))) j +
          ∑ i, (N i : ℝ) * (scaledRow i j.castSucc : ℝ) := by rw [hcBaseCoord]
      _ = ∑ i, (u i + (N i : ℝ) * (D i : ℝ)) * (B i j : ℝ) := by
            rw [Matrix.vecMul, dotProduct, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl ?_
            intro i _
            rw [hscaledCoeff]
            simp only [Matrix.map_apply, Rat.coe_castHom]
            ring
      _ = (w ᵥ* (B.map (Rat.castHom ℝ))) j := by
            simp [w, Matrix.vecMul, dotProduct]
  let β : ℝ := w ⬝ᵥ (fun i ↦ (d i : ℝ))
  have hβ :
      β = u ⬝ᵥ (fun i ↦ (d i : ℝ)) + (shift : ℝ) := by
    calc
      β = ∑ i, (u i + (N i : ℝ) * (D i : ℝ)) * (d i : ℝ) := by
        simp [β, w, dotProduct]
      _ = (∑ i, u i * (d i : ℝ)) +
          ∑ i, (N i : ℝ) * ((scaledRow i (Fin.last n) : ℤ) : ℝ) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl ?_
            intro i _
            rw [hscaledRhs]
            ring
      _ = u ⬝ᵥ (fun i ↦ (d i : ℝ)) + (shift : ℝ) := by
            simp [dotProduct, shift]
  have hβNotInteger : β ∉ Set.range (Int.cast : ℤ → ℝ) := by
    rintro ⟨a, ha⟩
    apply huValueNotInteger
    refine ⟨a - shift, ?_⟩
    have hvalue :
        u ⬝ᵥ (fun i ↦ (d i : ℝ)) = (a : ℝ) - (shift : ℝ) := by
      rw [hβ] at ha
      linarith
    calc
      ((a - shift : ℤ) : ℝ) = (a : ℝ) - (shift : ℝ) := by norm_num
      _ = u ⬝ᵥ (fun i ↦ (d i : ℝ)) := hvalue.symm
  obtain ⟨x₀, hx₀P, hx₀Eq⟩ := hattain
  refine ⟨c, β, ?_, hβNotInteger⟩
  constructor
  · refine ⟨x₀, hx₀P, ?_⟩
    calc
      (Int.cast ∘ c : Fin n → ℝ) ⬝ᵥ x₀ =
          w ⬝ᵥ (B.map (Rat.castHom ℝ) *ᵥ x₀) := by
            rw [hc, Matrix.dotProduct_mulVec]
      _ = β := by rw [hx₀Eq]
  · rintro z ⟨x, hxP, rfl⟩
    calc
      (Int.cast ∘ c : Fin n → ℝ) ⬝ᵥ x =
          w ⬝ᵥ (B.map (Rat.castHom ℝ) *ᵥ x) := by
            rw [hc, Matrix.dotProduct_mulVec]
      _ ≤ w ⬝ᵥ (fun i ↦ (d i : ℝ)) := by
            exact Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (hvalid x hxP i) (hw i)
      _ = β := rfl

/-- Integrality of all attained
integral-objective maxima forces every minimal face to contain an integral point. -/
private lemma rationalMinimalFace_containsIntegralPoint_of_integralMaxima
    (P : Set (Fin n → ℝ)) (hP : is_rational_polyhedron P)
    {F : Set (Fin n → ℝ)} (hF : IsMinimalFaceOf ℝ P F)
    (hmaxima : ∀ c z,
      IsGreatest (((Int.cast ∘ c) ⬝ᵥ ·) '' P) z →
        ∃ a : ℤ, z = a) :
    ∃ x ∈ F, x ∈ ℤ^n := by
  classical
  -- If the face had no lattice point, its equality system would yield a forbidden maximum.
  by_contra hNoIntegralPoint
  obtain ⟨k, B, d, hF_eq, hvalid, hB⟩ :=
    rationalMinimalFace_eq_validRationalSystem P hP hF
  have hnoSolution : ¬ RationalLinearSystem.hasIntegerSolution B d := by
    intro hsolution
    obtain ⟨xInt, hxIntEq⟩ :=
      (RationalLinearSystem.hasIntegerSolution_iff B d).mp hsolution
    let x : Fin n → ℝ := fun j ↦ (xInt j : ℝ)
    have hxRealEq :
        B.map (Rat.castHom ℝ) *ᵥ x = fun i ↦ (d i : ℝ) := by
      funext i
      have hi := congrFun hxIntEq i
      calc
        (B.map (Rat.castHom ℝ) *ᵥ x) i =
            (Rat.castHom ℝ) ((B *ᵥ fun j ↦ (xInt j : ℚ)) i) := by
          simpa only [x, Function.comp_def, map_intCast] using
            (RingHom.map_mulVec (Rat.castHom ℝ) B (fun j ↦ (xInt j : ℚ)) i).symm
        _ = (d i : ℝ) := congrArg (Rat.castHom ℝ) hi
    have hxF : x ∈ F := by
      rw [hF_eq]
      exact hxRealEq
    have hxInteger : x ∈ ℤ^n := by
      exact mem_integerVectors_iff.mpr ⟨xInt, rfl⟩
    exact hNoIntegralPoint ⟨x, hxF, hxInteger⟩
  obtain ⟨x₀, hx₀F⟩ := hF.nonempty
  have hattain :
      ∃ x ∈ P, B.map (Rat.castHom ℝ) *ᵥ x = fun i ↦ (d i : ℝ) := by
    refine ⟨x₀, hF.isExtreme.subset hx₀F, ?_⟩
    rw [hF_eq] at hx₀F
    exact hx₀F
  obtain ⟨c, β, hgreatest, hβNotInteger⟩ :=
    existsIntegralObjectiveWithNonintegralMaximum_of_noIntegerSolution
      P B d hB hvalid hattain hnoSolution
  obtain ⟨a, hβInteger⟩ := hmaxima c β hgreatest
  -- The Farkas certificate made this same attained value nonintegral.
  exact hβNotInteger ⟨a, hβInteger.symm⟩

/-- A rational polyhedron is integral if and only if every finite maximum of an integral
linear objective over it is an integer. -/
theorem rational_polyhedron_is_integral_iff_integral_linear_maxima_are_integer
    (P : Set (Fin n → ℝ)) (hP : is_rational_polyhedron P) :
    ReasLib.Optimization.IntegerProgramming.is_integral P ↔
      ∀ c z,
        IsGreatest (((Int.cast ∘ c) ⬝ᵥ ·) '' P) z →
          ∃ k : ℤ, z = k := by
  constructor
  · intro hIntegral c z hz
    obtain ⟨x, hxInteger, hxValue⟩ :=
      (rational_polyhedron_is_integral_iff_maxima_attained_by_integral_points P hP).mp
        hIntegral (Int.cast ∘ c) z hz
    obtain ⟨xInt, hxCast⟩ := mem_integerVectors_iff.mp hxInteger.2
    refine ⟨∑ i, c i * xInt i, ?_⟩
    -- The objective at an integral point is the cast of the corresponding integer sum.
    rw [← hxValue]
    simp [hxCast, dotProduct]
  · intro hmaxima
    apply (rational_polyhedron_is_integral_iff_minimal_faces_contain_integral_point P hP).mpr
    intro F hF
    -- Integer Farkas supplies a forbidden nonintegral maximum if this face has no lattice point.
    exact rationalMinimalFace_containsIntegralPoint_of_integralMaxima P hP hF hmaxima

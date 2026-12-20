/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InnerProductSpace.Hyperplane
public import ReasLib.Analysis.InnerProductSpace.Chebyshev

/-!
# Nearest points on hyperplanes

A level set `{z | ⟪z, u⟫_ℝ = η}` with nonzero normal `u` is a translate of
the kernel of its defining functional. In a real Hilbert space this hyperplane
is Chebyshev, so each point has a unique nearest point on it. The projection
adds `((η - ⟪x, u⟫_ℝ) / ‖u‖ ^ 2) • u` to `x`, and the distance to that
projection is `|⟪x, u⟫_ℝ - η| / ‖u‖`.

## References

* Heinz H. Bauschke and Patrick L. Combettes,
  *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, Chapter 3.
-/

universe u

open scoped InnerProductSpace

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The level set with nonzero normal `u` is the translate of the kernel of
`x ↦ ⟪x, u⟫_ℝ` through the point `(η / ‖u‖ ^ 2) • u`. -/
private lemma innerProductLevelSet_eq_mk'_ker_innerSLFlip (u : H) (η : ℝ) (hu : u ≠ 0) :
    innerProductLevelSet u η =
      (AffineSubspace.mk' ((η / ‖u‖ ^ 2) • u) (innerSLFlip ℝ u).toLinearMap.ker : Set H) := by
  have hu_sq : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  have hbase : ⟪(η / ‖u‖ ^ 2) • u, u⟫_ℝ = η := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hu_sq]
  ext x
  -- Membership is equivalent to the displacement from the base point lying in the kernel.
  change x ∈ innerProductLevelSet u η ↔
    x ∈ AffineSubspace.mk' ((η / ‖u‖ ^ 2) • u) (innerSLFlip ℝ u).toLinearMap.ker
  rw [mem_innerProductLevelSet_iff, AffineSubspace.mem_mk', LinearMap.mem_ker]
  change ⟪x, u⟫_ℝ = η ↔ (innerSLFlip ℝ u) (x - (η / ‖u‖ ^ 2) • u) = 0
  rw [innerSLFlip_apply_apply, inner_sub_left, hbase, sub_eq_zero]

variable [CompleteSpace H]

/-- A real inner-product level set with nonzero normal in a complete space is Chebyshev. -/
public theorem isChebyshev_innerProductLevelSet (u : H) (η : ℝ) (hu : u ≠ 0) :
    IsChebyshev (innerProductLevelSet u η) := by
  -- The kernel translate supplies both the base point and convexity.
  have hnonempty : (innerProductLevelSet u η).Nonempty := by
    refine ⟨(η / ‖u‖ ^ 2) • u, ?_⟩
    rw [innerProductLevelSet_eq_mk'_ker_innerSLFlip u η hu]
    exact AffineSubspace.self_mem_mk' _ _
  have hconvex : Convex ℝ (innerProductLevelSet u η) := by
    rw [innerProductLevelSet_eq_mk'_ker_innerSLFlip u η hu]
    exact (AffineSubspace.mk' ((η / ‖u‖ ^ 2) • u) (innerSLFlip ℝ u).toLinearMap.ker).convex
  exact isChebyshev_of_nonempty_isClosed_convex hnonempty (isClosed_innerProductLevelSet u η) hconvex

/-- In a complete real inner product space, the metric projection of `x` onto
`{z | ⟪z, u⟫_ℝ = η}` for nonzero `u` is obtained by correcting `x` along `u`. -/
public theorem projectionPoint_innerProductLevelSet (u : H) (η : ℝ) (hu : u ≠ 0) (x : H) :
    projectionPoint (innerProductLevelSet u η) (isChebyshev_innerProductLevelSet u η hu) x =
      x + ((η - ⟪x, u⟫_ℝ) / ‖u‖ ^ 2) • u := by
  -- Chebyshev uniqueness identifies the orthogonal foot with the selected projection point.
  calc
    projectionPoint (innerProductLevelSet u η) (isChebyshev_innerProductLevelSet u η hu) x =
        x - ((⟪x, u⟫_ℝ - η) / ‖u‖ ^ 2) • u :=
      (eq_projectionPoint_of_isBestApproximation _ (isChebyshev_innerProductLevelSet u η hu)
        (isBestApproximation_innerProductLevelSet_orthogonalFoot u η hu x)).symm
    _ = x + ((η - ⟪x, u⟫_ℝ) / ‖u‖ ^ 2) • u := by
      rw [sub_eq_add_neg, ← neg_smul, ← neg_div, neg_sub]

/-- In a complete real inner product space, the distance from `x` to its projection onto
a level set with nonzero normal `u` is the absolute inner-product defect divided by `‖u‖`. -/
public theorem dist_projectionPoint_innerProductLevelSet
    (u : H) (η : ℝ) (hu : u ≠ 0) (x : H) :
    dist x (projectionPoint (innerProductLevelSet u η) (isChebyshev_innerProductLevelSet u η hu) x) =
      |⟪x, u⟫_ℝ - η| / ‖u‖ := by
  calc
    dist x (projectionPoint (innerProductLevelSet u η) (isChebyshev_innerProductLevelSet u η hu) x) =
        Metric.infDist x (innerProductLevelSet u η) :=
      (projectionPoint_isBestApproximation _ (isChebyshev_innerProductLevelSet u η hu) x).2
    _ = |⟪x, u⟫_ℝ - η| / ‖u‖ := Metric.infDist_innerProductLevelSet x u η hu

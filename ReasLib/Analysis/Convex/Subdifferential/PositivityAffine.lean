/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Subdifferential.Positivity
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-!
# Strict positivity inequalities under affine precomposition

For a function strictly positive on a set, the corresponding positivity
inequality holds at two points whose affine images lie in that set. A
whole-space subgradient at the first image is transported by the adjoint
of the affine map's linear part. For a matrix map with a translation, this
transport is multiplication by the transpose.

## References

* Yurii Nesterov, *Lectures on Convex Optimization* (2018), Chapter 7.
-/

public section

universe u v

namespace StrictlyPositiveOn

/-- If `f` is strictly positive on `Qx` and `g x, g y ∈ Qx`, its affine pullback
satisfies the positivity inequality with the vector `g.linear.adjoint h` for each
whole-space subgradient `h` of `f` at `g x`. -/
theorem inequality_comp_affineMap
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type v} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {Qx : Set F} {f : F → ℝ}
    (hf : StrictlyPositiveOn Qx f) (g : E →ᵃ[ℝ] F)
    {x y : E}
    (hx : x ∈ g ⁻¹' Qx) (hy : y ∈ g ⁻¹' Qx)
    {h : F} (hh : h ∈ subdifferentialWithin Set.univ f (g x)) :
    0 ≤ f (g y) + f (g x) + inner ℝ (g.linear.adjoint h) (y - x) := by
  have hineq := hf.inequality (x := g x) (y := g y) hx hy hh
  have hgsub : g y - g x = g.linear (y - x) := by
    simpa using (g.linear_apply_vsub y x).symm
  have hinner : inner ℝ h (g y - g x) = inner ℝ (g.linear.adjoint h) (y - x) := by
    rw [hgsub, ← g.linear.adjoint_inner_left]
  simpa only [hinner] using hineq

/-- If `f` is strictly positive on `Qx` and the translated matrix images of `x` and
`y` lie in `Qx`, the pullback satisfies the positivity inequality with the vector
`A.transpose.toEuclideanLin g` for each whole-space subgradient `g` at `A.toEuclideanLin x + b`. -/
theorem inequality_comp_matrix_add
    {n m : ℕ}
    {Qx : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : StrictlyPositiveOn Qx f)
    (A : Matrix (Fin n) (Fin m) ℝ) (b : EuclideanSpace ℝ (Fin n))
    {x y : EuclideanSpace ℝ (Fin m)}
    (hx : A.toEuclideanLin x + b ∈ Qx)
    (hy : A.toEuclideanLin y + b ∈ Qx)
    {g : EuclideanSpace ℝ (Fin n)}
    (hg : g ∈ subdifferentialWithin Set.univ f (A.toEuclideanLin x + b)) :
    0 ≤
      f (A.toEuclideanLin y + b) + f (A.toEuclideanLin x + b) +
        inner ℝ (A.transpose.toEuclideanLin g) (y - x) := by
  let T := A.toEuclideanLin.toAffineMap +ᵥ AffineMap.const ℝ (EuclideanSpace ℝ (Fin m)) b
  have hlinear : T.linear = A.toEuclideanLin := by
    simp only [T, AffineMap.vadd_linear, AffineMap.const_linear,
      LinearMap.toAffineMap_linear, add_zero]
  have hadjoint : A.toEuclideanLin.adjoint = A.transpose.toEuclideanLin := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.toEuclideanLin_conjTranspose_eq_adjoint A).symm
  have hineq := hf.inequality_comp_affineMap T (x := x) (y := y) hx hy hg
  rw [hlinear, hadjoint] at hineq
  exact hineq

end StrictlyPositiveOn

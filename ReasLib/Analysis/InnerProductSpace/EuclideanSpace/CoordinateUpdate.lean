/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-!
# Coordinate replacement in Euclidean space

`coordinateReplace i y t` assigns the value `t` to coordinate `i` of `y`
and preserves every other coordinate. For fixed `i` and `y`, the replacements
form an affine line parametrized by the new coordinate. Replacement also
commutes with simultaneous linear combinations of base vectors and new values.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*, Chapter 3.
-/

public section

/-- Replacing coordinate `i0` of `y` by `t` gives the point with that coordinate value on the
coordinate line through `y` parallel to the `i0`-axis. -/
@[expose] noncomputable def coordinateReplace
    {n : ℕ} (i0 : Fin n) (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  y + EuclideanSpace.single i0 (t - y.ofLp i0)

/-- Coordinate replacement sets coordinate `i0` to `t` and agrees with `y` at every other
coordinate. -/
lemma coordinateReplace_apply
    {n : ℕ} (i0 : Fin n) (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) (j : Fin n) :
    coordinateReplace i0 y t j = if j = i0 then t else y.ofLp j := by
  by_cases hj : j = i0
  · subst j
    simp [coordinateReplace]
  · simp [coordinateReplace, hj]

/-- The affine map through the replacements at `0` and `1` gives the replacement at every real
parameter `t`. -/
lemma EuclideanSpace.lineMap_coordinateReplace_apply
    {n : ℕ} (i0 : Fin n) (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    (AffineMap.lineMap (coordinateReplace i0 y 0) (coordinateReplace i0 y 1)) t =
      coordinateReplace i0 y t := by
  apply PiLp.ext
  intro j
  rw [AffineMap.lineMap_apply_module']
  by_cases hj : j = i0
  · subst j
    simp [coordinateReplace_apply]
  · simp [coordinateReplace_apply, hj]

/-- Coordinate replacement commutes with two-term linear combinations of the base vectors and
replacement values for arbitrary real coefficients. -/
lemma EuclideanSpace.coordinateReplace_smul_add
    {n : ℕ} (i0 : Fin n) (y z : EuclideanSpace ℝ (Fin n)) (s t a b : ℝ) :
    coordinateReplace i0 (a • y + b • z) (a • s + b • t) =
      a • coordinateReplace i0 y s + b • coordinateReplace i0 z t := by
  apply PiLp.ext
  intro j
  by_cases hj : j = i0
  · subst j
    simp [coordinateReplace_apply]
  · simp [coordinateReplace_apply, hj]

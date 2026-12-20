/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Normed.CoordinateDual
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Coordinate gradients on real finite products

For a scalar field on `Fin n → ℝ`, `euclideanGradientAt` collects the values of the Fréchet
derivative on the standard coordinate vectors. The derivative in any direction is the dot
product with this vector. At a differentiability point, that pairing also gives the derivative
of the corresponding affine line restriction at zero. Under the coordinate equivalence
with `EuclideanSpace`, the vector agrees with the coordinates of the inner-product gradient
of the pulled-back function.
-/

@[expose] public section

open scoped BigOperators

/-- The Euclidean gradient vector of a scalar field on `ℝⁿ`, given by the coordinates of its
Fréchet derivative on the standard basis. -/
noncomputable def euclideanGradientAt {n : ℕ}
    (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => (fderiv ℝ f x) (Pi.single i (1 : ℝ))

/-- The Fréchet derivative applied to a direction equals the dot product of the
coordinate gradient with that direction. -/
theorem fderiv_apply_eq_dot_euclideanGradientAt {n : ℕ}
    (f : (Fin n → ℝ) → ℝ) (x y : Fin n → ℝ) :
    (fderiv ℝ f x) y = euclideanGradientAt f x ⬝ᵥ y := by
  have hy :
      y = ∑ i : Fin n, Pi.single (M := fun _ => ℝ) i (y i) := by
    ext j
    simp
  calc
    (fderiv ℝ f x) y =
        (fderiv ℝ f x) (∑ i : Fin n, Pi.single (M := fun _ => ℝ) i (y i)) := by
      exact congrArg (fderiv ℝ f x) hy
    _ = ∑ i : Fin n, (fderiv ℝ f x) (Pi.single (M := fun _ => ℝ) i (y i)) := by
      rw [map_sum]
    _ = ∑ i : Fin n, y i * (fderiv ℝ f x) (Pi.single (M := fun _ => ℝ) i (1 : ℝ)) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [show Pi.single (M := fun _ => ℝ) i (y i) =
          y i • Pi.single (M := fun _ => ℝ) i (1 : ℝ) by
            ext j
            by_cases h : j = i
            · subst h
              simp
            · simp [h]]
      rw [map_smul]
      simp [smul_eq_mul]
    _ = euclideanGradientAt f x ⬝ᵥ y := by
      simp [euclideanGradientAt, dotProduct, mul_comm]

/-- At a differentiability point, the Fréchet derivative is the dot-product functional of
the coordinate gradient. -/
theorem hasFDerivAt_dotProductStrongDual_euclideanGradientAt {n : ℕ}
    {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (hf : DifferentiableAt ℝ f x) :
    HasFDerivAt f (dotProductStrongDual (euclideanGradientAt f x)) x := by
  have h : fderiv ℝ f x = dotProductStrongDual (euclideanGradientAt f x) := by
    ext y
    rw [fderiv_apply_eq_dot_euclideanGradientAt, dotProductStrongDual_apply]
  rw [← h]
  exact hf.hasFDerivAt

-- Proof sketch: compose the differentiability of `f` at `x` with the affine line
-- `t ↦ x + t • y`; the resulting one-variable derivative at `0` is the Fréchet derivative applied
-- to `y`, and for `ℝⁿ` this is the dot product of `y` with the coordinate gradient vector.
/-- If `f : ℝⁿ → ℝ` is differentiable at `x`, then for every direction `y` the
directional derivative along the line `t ↦ x + t • y` exists as a finite bilateral derivative, and
its value is the Euclidean pairing `euclideanGradientAt f x ⬝ᵥ y`, i.e. `⟨∇ f(x), y⟩`. -/
theorem directionalDerivative_eq_dot_euclideanGradient_of_differentiableAt {n : ℕ}
    (f : (Fin n → ℝ) → ℝ) {x y : Fin n → ℝ}
    (hfdiff : DifferentiableAt ℝ f x) :
    HasDerivAt (fun t : ℝ => f (x + t • y)) (euclideanGradientAt f x ⬝ᵥ y) 0 := by
  have hline : HasDerivAt (fun t : ℝ => f (x + t • y)) ((fderiv ℝ f x) y) 0 := by
    simpa [HasLineDerivAt] using hfdiff.hasFDerivAt.hasLineDerivAt y
  simpa only [fderiv_apply_eq_dot_euclideanGradientAt] using hline

/-- The gradient of the pullback of `f` along the Euclidean coordinate equivalence,
expressed in those coordinates, is the coordinate gradient of `f`. -/
theorem euclideanGradientAt_eq_coords_gradient
    {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hdiff : DifferentiableAt ℝ f x) :
    (EuclideanSpace.equiv (Fin n) ℝ)
        (gradient (fun z => f ((EuclideanSpace.equiv (Fin n) ℝ) z))
          ((EuclideanSpace.equiv (Fin n) ℝ).symm x)) =
      euclideanGradientAt f x := by
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  have hcomp :
      HasFDerivAt (fun z => f (e z)) ((fderiv ℝ f x).comp e.toContinuousLinearMap)
        (e.symm x) := by
    simpa [Function.comp_def] using hdiff.hasFDerivAt.comp (e.symm x) e.hasFDerivAt
  have hmap :
      (fderiv ℝ f x).comp e.toContinuousLinearMap =
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (e.symm (euclideanGradientAt f x)) := by
    ext z
    change (fderiv ℝ f x) (e z) =
      inner ℝ (e.symm (euclideanGradientAt f x)) z
    rw [fderiv_apply_eq_dot_euclideanGradientAt]
    change euclideanGradientAt f x ⬝ᵥ z.ofLp = inner ℝ (e.symm (euclideanGradientAt f x)) z
    simp [EuclideanSpace.inner_eq_star_dotProduct, e, dotProduct_comm]
  rw [hmap] at hcomp
  have hgrad := ((hasGradientAt_iff_hasFDerivAt).2 hcomp).gradient
  change e _ = _
  rw [hgrad, e.apply_symm_apply]

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang, Chenyi Li
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.EReal.Basic
public import Mathlib.Algebra.Order.Group.PosPart

/-!
# Constraint residuals

This module bundles affine equality residuals and multiplier families as Euclidean
vectors. For extended-real inequalities, it takes the positive part after conversion
to real values and proves that this operation cannot increase the Euclidean norm.

It also defines the affine linearized residual `c + Aᵀ d` and shows how it scales
when the base residual and step are rescaled together.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 3.
* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 13.
-/

@[expose] public section

open Matrix
open WithLp (toLp)
open scoped BigOperators

namespace ReasLib.Optimization.Constraints

noncomputable section

variable {m n p : ℕ}

/-- Coordinatewise positive part of an extended-real constraint family after taking `toReal`. -/
def ereal_positive_part_constraint
    (g : Fin m → (Fin n → ℝ) → EReal) (x : Fin n → ℝ) : Fin m → ℝ :=
  fun i ↦ max (EReal.toReal (g i x)) 0

/-- The positive-part EReal constraint residual bundled in `EuclideanSpace`. -/
abbrev ereal_positive_part_constraint_vector
    (g : Fin m → (Fin n → ℝ) → EReal) (x : Fin n → ℝ) : EuclideanSpace ℝ (Fin m) :=
  toLp 2 (ereal_positive_part_constraint g x)

/-- The EReal constraint family converted coordinatewise to a Euclidean vector. -/
abbrev ereal_constraint_vector
    (g : Fin m → (Fin n → ℝ) → EReal) (x : Fin n → ℝ) : EuclideanSpace ℝ (Fin m) :=
  toLp 2 (fun i ↦ EReal.toReal (g i x))

/-- The affine equality residual `A *ᵥ x + b` bundled in Euclidean space. -/
abbrev affine_equality_residual_vector
    (A : Matrix (Fin p) (Fin n) ℝ) (b : Fin p → ℝ) (x : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin p) :=
  toLp 2 (A *ᵥ x + b)

/-- An inequality multiplier family bundled in its Euclidean multiplier space. -/
abbrev inequality_multiplier_vector (y : Fin m → ℝ) : EuclideanSpace ℝ (Fin m) :=
  toLp 2 y

/-- An equality multiplier family bundled in its Euclidean multiplier space. -/
abbrev equality_multiplier_vector (z : Fin p → ℝ) : EuclideanSpace ℝ (Fin p) :=
  toLp 2 z

/-- The positive-part EReal residual vector has norm at most that of the full constraint vector. -/
theorem ereal_positive_part_constraint_vector_norm_le
    (g : Fin m → (Fin n → ℝ) → EReal) (x : Fin n → ℝ) :
    ‖ereal_positive_part_constraint_vector g x‖ ≤ ‖ereal_constraint_vector g x‖ := by
  have hcoord :
      ∀ i : Fin m,
        ‖ereal_positive_part_constraint_vector g x i‖ ^ (2 : ℕ) ≤
          ‖ereal_constraint_vector g x i‖ ^ (2 : ℕ) := by
    intro i
    have hcoordNorm :
        ‖ereal_positive_part_constraint_vector g x i‖ ≤ ‖ereal_constraint_vector g x i‖ := by
      by_cases hi : 0 ≤ EReal.toReal (g i x)
      · simp [ereal_positive_part_constraint, hi]
      · have hi' : EReal.toReal (g i x) ≤ 0 := le_of_not_ge hi
        simp [ereal_positive_part_constraint, hi']
    nlinarith [hcoordNorm, norm_nonneg (ereal_positive_part_constraint_vector g x i),
      norm_nonneg (ereal_constraint_vector g x i)]
  have hPosSq :
      ‖ereal_positive_part_constraint_vector g x‖ ^ (2 : ℕ) =
        ∑ i : Fin m, ‖ereal_positive_part_constraint_vector g x i‖ ^ (2 : ℕ) := by
    simpa using
      (PiLp.norm_sq_eq_of_L2 (fun _ : Fin m ↦ ℝ)
        (ereal_positive_part_constraint_vector g x))
  have hConstraintSq :
      ‖ereal_constraint_vector g x‖ ^ (2 : ℕ) =
        ∑ i : Fin m, ‖ereal_constraint_vector g x i‖ ^ (2 : ℕ) := by
    simpa using
      (PiLp.norm_sq_eq_of_L2 (fun _ : Fin m ↦ ℝ) (ereal_constraint_vector g x))
  have hSq :
      ‖ereal_positive_part_constraint_vector g x‖ ^ (2 : ℕ) ≤
        ‖ereal_constraint_vector g x‖ ^ (2 : ℕ) := by
    rw [hPosSq, hConstraintSq]
    exact Finset.sum_le_sum fun i _ ↦ hcoord i
  nlinarith [hSq, norm_nonneg (ereal_positive_part_constraint_vector g x),
    norm_nonneg (ereal_constraint_vector g x)]

/-- The affine linearized constraint vector `c + Aᵀ d`. -/
def linearizedResidual
    (c : EuclideanSpace ℝ (Fin m)) (A : Matrix (Fin n) (Fin m) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  c + Matrix.toEuclideanLin A.transpose d

/-- The whole affine residual vector is the sum of the residual `c` and the
Jacobian-transpose action `Aᵀ d`. -/
theorem linearizedResidual_eq
    (c : EuclideanSpace ℝ (Fin m)) (A : Matrix (Fin n) (Fin m) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) :
    linearizedResidual c A d = c + Matrix.toEuclideanLin A.transpose d :=
  rfl

/-- Each coordinate of the affine residual is the corresponding sum in `c + Aᵀ d`. -/
@[simp] theorem linearizedResidual_apply
    (c : EuclideanSpace ℝ (Fin m)) (A : Matrix (Fin n) (Fin m) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    linearizedResidual c A d i = c i + (Matrix.toEuclideanLin A.transpose d) i :=
  rfl

/-- Scaling both the residual vector and the step scales the affine residual by the same factor. -/
theorem linearizedResidual_smul
    (ck : EuclideanSpace ℝ (Fin m)) (Ak : Matrix (Fin n) (Fin m) ℝ) (θ : ℝ)
    (d : EuclideanSpace ℝ (Fin n)) :
    linearizedResidual (θ • ck) Ak (θ • d) =
      θ • linearizedResidual ck Ak d := by
  simp only [linearizedResidual, map_smul, smul_add]

/-- For nonzero `θ`, dividing the step by `θ` in the unscaled system divides the scaled affine
residual by `θ`. -/
theorem linearizedResidual_inv_smul
    (ck : EuclideanSpace ℝ (Fin m)) (Ak : Matrix (Fin n) (Fin m) ℝ) (θ : ℝ)
    (d : EuclideanSpace ℝ (Fin n)) (hθ : θ ≠ 0) :
    linearizedResidual ck Ak (θ⁻¹ • d) =
      θ⁻¹ • linearizedResidual (θ • ck) Ak d := by
  have hc : θ⁻¹ • (θ • ck) = ck := by
    rw [smul_smul, inv_mul_cancel₀ hθ, one_smul]
  simpa only [hc] using (linearizedResidual_smul (θ • ck) Ak θ⁻¹ d)

end
end ReasLib.Optimization.Constraints

end

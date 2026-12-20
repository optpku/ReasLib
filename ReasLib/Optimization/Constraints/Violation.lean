/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Order.Group.PosPart
public import ReasLib.Optimization.Constraints.Vector

/-!
# Euclidean measures of constraint violation

For inequalities of the form `gᵢ(x) ≤ 0`, the violation is the Euclidean
norm of the vector of positive parts of the constraint values. This norm
is bounded by the norm of the full constraint vector. The module also
provides the coordinatewise negative part on Euclidean space.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 8.
-/

@[expose] public section

universe u

noncomputable section

open WithLp (toLp)

section

variable {E : Type u} {m : ℕ}

/-- The Euclidean norm of the positive part of the inequality-constraint vector `g x`. -/
def positive_constraint_violation
    (g : E → Fin m → ℝ) (x : E) : ℝ :=
  ‖(toLp 2 ((g x)⁺) : EuclideanSpace ℝ (Fin m))‖

-- Proof sketch: unfold `positive_constraint_violation`; it is definitionally the Euclidean norm
-- of the positive-part vector `[(g x)]_+`.
/-- Evaluating `positive_constraint_violation g x` gives the Euclidean norm of the positive part
of the constraint vector `g x`. -/
@[simp] theorem positive_constraint_violation_def
    {g : E → Fin m → ℝ} {x : E} :
    positive_constraint_violation g x =
      ‖(toLp 2 ((g x)⁺) : EuclideanSpace ℝ (Fin m))‖ := by
  -- The residual norm is the definition of `positive_constraint_violation`.
  rfl

end

end

/-- The Euclidean norm of the coordinatewise positive part `[(g(x))]_+` is bounded by the
Euclidean norm of the full constraint vector `g(x)`. -/
theorem positive_constraint_violation_norm_le
    (g : Fin m → E → ℝ) (x : E) :
    positive_constraint_violation (fun y i ↦ g i y) x ≤
      ‖dual_projected_subgradient_constraint_vector g x‖ := by
  let posVec : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 ((fun i : Fin m ↦ g i x)⁺)
  let constraintVec : EuclideanSpace ℝ (Fin m) := dual_projected_subgradient_constraint_vector g x
  -- Compare the positive-part and full constraint vectors coordinatewise.
  have hcoord :
      ∀ i : Fin m,
        ‖posVec i‖ ^ (2 : ℕ) ≤ ‖constraintVec i‖ ^ (2 : ℕ) := by
    intro i
    have hcoordNorm : ‖posVec i‖ ≤ ‖constraintVec i‖ := by
      by_cases hi : 0 ≤ g i x
      · simp [posVec, constraintVec, hi]
      · have hi' : g i x ≤ 0 := le_of_not_ge hi
        simp [posVec, constraintVec, hi']
    nlinarith [hcoordNorm, norm_nonneg (posVec i), norm_nonneg (constraintVec i)]
  have hPosSq :
      ‖posVec‖ ^ (2 : ℕ) = ∑ i : Fin m, ‖posVec i‖ ^ (2 : ℕ) := by
    simpa [posVec] using (PiLp.norm_sq_eq_of_L2 (fun _ : Fin m ↦ ℝ) posVec)
  have hConstraintSq :
      ‖constraintVec‖ ^ (2 : ℕ) = ∑ i : Fin m, ‖constraintVec i‖ ^ (2 : ℕ) := by
    simpa [constraintVec] using (PiLp.norm_sq_eq_of_L2 (fun _ : Fin m ↦ ℝ) constraintVec)
  have hSq : ‖posVec‖ ^ (2 : ℕ) ≤ ‖constraintVec‖ ^ (2 : ℕ) := by
    -- Summing the coordinatewise square bounds gives the Euclidean square-norm comparison.
    rw [hPosSq, hConstraintSq]
    exact Finset.sum_le_sum fun i _ ↦ hcoord i
  -- Compare the two nonnegative norms through their squares.
  rw [positive_constraint_violation_def]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hSq

namespace ReasLib.Optimization.Constraints

/-- The negative part of a Euclidean vector, taken separately in each real coordinate. -/
noncomputable def coordinateNegPart {ι : Type*} (v : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ (v i)⁻

/-- The coordinatewise negative-part operation on Euclidean space as a `NegPart` value. -/
@[reducible] noncomputable def euclideanNegPart {ι : Type*} : NegPart (EuclideanSpace ℝ ι) where
  negPart := coordinateNegPart

/-- Each coordinate of the negative part of a Euclidean vector is the scalar negative part. -/
@[simp] theorem coordinateNegPart_apply {ι : Type*} (v : EuclideanSpace ℝ ι) (i : ι) :
    coordinateNegPart v i = (v i)⁻ :=
  rfl

end ReasLib.Optimization.Constraints

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Proximal.LinearImage
public import ReasLib.Optimization.Algorithms.ADMM.LinearComposite
public import ReasLib.Optimization.Proximal.Envelope

/-!
# ADMM splitting for a sum with a linear composition

For the objective `f₁(x) + f₂(A x)`, the split formulation introduces copies
`w = x` and `z = A x`. The `x` update solves a linear equation with normal
operator `I + A† A`, which is invertible for a continuous linear map between
real Hilbert spaces. The two copies are then selected by proximal updates,
and their multipliers are incremented by the corresponding constraint
residuals times the penalty.

The trajectory predicate records the five initial values and these update laws.
-/

noncomputable section
public section

universe u v

open ContinuousLinearMap
open scoped InnerProduct

section

variable {X : Type u} {Y : Type v}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- The ADMM version-2 normal operator `I + Aᵀ A` is invertible for a continuous linear map
between complete real inner-product spaces. -/
lemma admm_sum_composition_v2_x_resolvent_isInvertible (A : X →L[ℝ] Y) :
    (1 + A† ∘L A).IsInvertible := by
  simpa [one_smul, add_comm] using
    (gram_shift_isInvertible_of_pos A.adjoint 1 zero_lt_one)

/-- The explicit `x`-update obtained by applying the inverse resolvent to the ADMM right-hand
side. -/
@[expose]
def admm_sum_composition_v2_x_update
    (ρ : PosReal) (A : X →L[ℝ] Y) (zk y1k : Y) (wk y2k : X) : X :=
  ((1 + A† ∘L A).inverse)
    (A.adjoint (zk - (1 / (ρ : ℝ)) • y1k) + (wk - (1 / (ρ : ℝ)) • y2k))

/-- The definitional expansion of the explicit ADMM sum-composition `x`-update. -/
@[simp] theorem admm_sum_composition_v2_x_update_eq
    (ρ : PosReal) (A : X →L[ℝ] Y) (zk y1k : Y) (wk y2k : X) :
    admm_sum_composition_v2_x_update ρ A zk y1k wk y2k =
      ((1 + A† ∘L A).inverse)
        (A.adjoint (zk - (1 / (ρ : ℝ)) • y1k) + (wk - (1 / (ρ : ℝ)) • y2k)) := rfl

end

section

variable {X : Type u} {Y : Type v}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- A version-2 sum-composition ADMM trajectory consists of five sequences satisfying the
prescribed initial values, linear `x` solve, proximal inclusions, and affine multiplier laws. -/
class IsADMMSumCompositionTrajectoryV2
    (ρ : PosReal) (f₁ : X → EReal) (f₂ : Y → EReal) (A : X →L[ℝ] Y)
    (x w y2 : ℕ → X) (z y1 : ℕ → Y)
    (x0 w0 y20 : X) (z0 y10 : Y) : Prop where
  x_zero : x 0 = x0
  w_zero : w 0 = w0
  y2_zero : y2 0 = y20
  z_zero : z 0 = z0
  y1_zero : y1 0 = y10
  x_step (k : ℕ) :
    x (k + 1) = admm_sum_composition_v2_x_update ρ A (z k) (y1 k) (w k) (y2 k)
  z_step (k : ℕ) :
    z (k + 1) ∈ prox[((((1 / ρ : PosReal) : EReal) • f₂))]
      (A (x (k + 1)) + (1 / (ρ : ℝ)) • y1 k)
  w_step (k : ℕ) :
    w (k + 1) ∈ prox[((((1 / ρ : PosReal) : EReal) • f₁))]
      (x (k + 1) + (1 / (ρ : ℝ)) • y2 k)
  y1_step (k : ℕ) :
    y1 (k + 1) = y1 k + (ρ : ℝ) • (A (x (k + 1)) - z (k + 1))
  y2_step (k : ℕ) :
    y2 (k + 1) = y2 k + (ρ : ℝ) • (x (k + 1) - w (k + 1))

namespace IsADMMSumCompositionTrajectoryV2

/-- The five initialization equations of a sum-composition ADMM trajectory. -/
theorem zero
    {ρ : PosReal}
    {f₁ : X → EReal} {f₂ : Y → EReal} {A : X →L[ℝ] Y}
    {x w y2 : ℕ → X} {z y1 : ℕ → Y}
    {x0 w0 y20 : X} {z0 y10 : Y}
    (h : IsADMMSumCompositionTrajectoryV2 ρ f₁ f₂ A x w y2 z y1 x0 w0 y20 z0 y10) :
    x 0 = x0 ∧ w 0 = w0 ∧ y2 0 = y20 ∧ z 0 = z0 ∧ y1 0 = y10 :=
  ⟨h.x_zero, h.w_zero, h.y2_zero, h.z_zero, h.y1_zero⟩

/-- The five per-iteration update equations of a sum-composition ADMM trajectory. -/
theorem step
    {ρ : PosReal}
    {f₁ : X → EReal} {f₂ : Y → EReal} {A : X →L[ℝ] Y}
    {x w y2 : ℕ → X} {z y1 : ℕ → Y}
    {x0 w0 y20 : X} {z0 y10 : Y}
    (h : IsADMMSumCompositionTrajectoryV2 ρ f₁ f₂ A x w y2 z y1 x0 w0 y20 z0 y10)
    (k : ℕ) :
    x (k + 1) = admm_sum_composition_v2_x_update ρ A (z k) (y1 k) (w k) (y2 k) ∧
      z (k + 1) ∈ prox[((((1 / ρ : PosReal) : EReal) • f₂))]
        (A (x (k + 1)) + (1 / (ρ : ℝ)) • y1 k) ∧
      w (k + 1) ∈ prox[((((1 / ρ : PosReal) : EReal) • f₁))]
        (x (k + 1) + (1 / (ρ : ℝ)) • y2 k) ∧
      y1 (k + 1) = y1 k + (ρ : ℝ) • (A (x (k + 1)) - z (k + 1)) ∧
      y2 (k + 1) = y2 k + (ρ : ℝ) • (x (k + 1) - w (k + 1)) :=
  ⟨h.x_step k, h.z_step k, h.w_step k, h.y1_step k, h.y2_step k⟩

/-- The first dual recursion agrees with the canonical ADMM multiplier update for `A x - z = 0`. -/
theorem y1_step_admm_multiplier_update
    {ρ : PosReal}
    {f₁ : X → EReal} {f₂ : Y → EReal} {A : X →L[ℝ] Y}
    {x w y2 : ℕ → X} {z y1 : ℕ → Y}
    {x0 w0 y20 : X} {z0 y10 : Y}
    (h : IsADMMSumCompositionTrajectoryV2 ρ f₁ f₂ A x w y2 z y1 x0 w0 y20 z0 y10)
    (k : ℕ) :
    y1 (k + 1) =
      admm_multiplier_update ρ A (-LinearMap.id) 0 (y1 k) (x (k + 1)) (z (k + 1)) := by
  calc
    y1 (k + 1) = y1 k + (ρ : ℝ) • (A (x (k + 1)) - z (k + 1)) := h.y1_step k
    _ = admm_multiplier_update ρ A (-LinearMap.id) 0 (y1 k) (x (k + 1)) (z (k + 1)) := by
      symm
      exact admm_multiplier_update_linear_composite_eq ρ A (y1 k) (x (k + 1)) (z (k + 1))

/-- The second dual recursion agrees with the canonical ADMM multiplier update for `x - w = 0`. -/
theorem y2_step_admm_multiplier_update
    {ρ : PosReal}
    {f₁ : X → EReal} {f₂ : Y → EReal} {A : X →L[ℝ] Y}
    {x w y2 : ℕ → X} {z y1 : ℕ → Y}
    {x0 w0 y20 : X} {z0 y10 : Y}
    (h : IsADMMSumCompositionTrajectoryV2 ρ f₁ f₂ A x w y2 z y1 x0 w0 y20 z0 y10)
    (k : ℕ) :
    y2 (k + 1) =
      admm_multiplier_update
        ρ
        (LinearMap.id : X →ₗ[ℝ] X)
        (-LinearMap.id)
        0
        (y2 k)
        (x (k + 1))
        (w (k + 1)) := by
  calc
    y2 (k + 1) = y2 k + (ρ : ℝ) • (x (k + 1) - w (k + 1)) := h.y2_step k
    _ =
        admm_multiplier_update
          ρ
          (LinearMap.id : X →ₗ[ℝ] X)
          (-LinearMap.id)
          0
          (y2 k)
          (x (k + 1))
          (w (k + 1)) := by
        symm
        exact admm_multiplier_update_linear_composite_eq
          ρ (LinearMap.id : X →ₗ[ℝ] X) (y2 k) (x (k + 1)) (w (k + 1))

end IsADMMSumCompositionTrajectoryV2

end

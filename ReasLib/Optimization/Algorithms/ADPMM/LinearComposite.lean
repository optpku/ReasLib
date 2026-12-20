/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ADPMM.Scheme
public import ReasLib.Optimization.Algorithms.ADMM.LinearComposite

/-!
# Linear-composite AD-LPMM

Splitting a composite term with the constraint `A x - z = 0` yields two
proximal updates. The first uses the adjoint of `A` applied to the scaled
constraint residual, and the second uses the same residual with the new
primal iterate. The multiplier then adds the penalty parameter times the
new constraint residual. Membership lemmas give these formulas for each
step of a linear-composite trajectory.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 15.
-/

@[expose] public section

noncomputable section

universe u v

section

variable {X : Type u} {Y : Type v}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/- The linear-composite specialization sets the second constraint map to `-I` and the offset to
zero, so the generic AD-LPMM residual becomes `A x - z + (1 / ρ) • y`. -/

/-- Membership in the linear-composite AD-LPMM `x`-step is equivalent to the corresponding
proximal update with residual `A xk - zk + (1 / ρ) • yk`. -/
@[simp] theorem mem_adlpmm_x_step_linear_composite_iff
    {f₁ : X → EReal} {ρ : PosReal} {A : X →ₗ[ℝ] Y} {α : PosReal}
    {xk xNext : X} {zk yk : Y} :
    xNext ∈ adlpmm_x_step f₁ ρ α A (-LinearMap.id) 0 xk zk yk ↔
      xNext ∈ prox[((((1 / α : PosReal) : EReal) • f₁))]
        (xk - ((ρ / α : PosReal) : ℝ) • A.adjoint (A xk - zk + (1 / (ρ : ℝ)) • yk)) := by
  simp [mem_adlpmm_x_step_iff, sub_eq_add_neg, add_left_comm, add_comm]

/-- Membership in the linear-composite AD-LPMM `z`-step is equivalent to the corresponding
proximal update with residual `A xNext - zk + (1 / ρ) • yk`. -/
@[simp] theorem mem_adlpmm_z_step_linear_composite_iff
    {f₂ : Y → EReal} {ρ β : PosReal} {A : X →ₗ[ℝ] Y} {xNext : X}
    {zk yk zNext : Y} :
    zNext ∈ adlpmm_z_step f₂ ρ β A (-LinearMap.id) 0 xNext zk yk ↔
      zNext ∈ prox[((((1 / β : PosReal) : EReal) • f₂))]
        (zk + ((ρ / β : PosReal) : ℝ) • (A xNext - zk + (1 / (ρ : ℝ)) • yk)) := by
  simp [mem_adlpmm_z_step_iff, sub_eq_add_neg, add_left_comm, add_comm]

namespace IsADLPMMTrajectory

/-- A linear-composite AD-LPMM trajectory satisfies the displayed proximal law for each `x` step. -/
theorem x_step_linear_composite
    {ρ : PosReal} {A : X →ₗ[ℝ] Y}
    {α : ADLPMMLinearizationParameter ρ A}
    {β : ADLPMMLinearizationParameter ρ (-LinearMap.id : Y →ₗ[ℝ] Y)}
    {h₁ : X → EReal} {h₂ : Y → EReal} {x : ℕ → X} {z y : ℕ → Y}
    {x0 : X} {z0 y0 : Y}
    (h : IsADLPMMTrajectory ρ A (-LinearMap.id) 0 α β h₁ h₂ x z y x0 z0 y0) (k : ℕ) :
    x (k + 1) ∈ prox[((((1 / α : PosReal) : EReal) • h₁))]
      (x k - ((ρ / α : PosReal) : ℝ) • A.adjoint (A (x k) - z k + (1 / (ρ : ℝ)) • y k)) := by
  simpa using mem_adlpmm_x_step_linear_composite_iff.mp (h.x_step k)

/-- A linear-composite AD-LPMM trajectory satisfies the displayed proximal law for each `z` step. -/
theorem z_step_linear_composite
    {ρ : PosReal} {A : X →ₗ[ℝ] Y}
    {α : ADLPMMLinearizationParameter ρ A}
    {β : ADLPMMLinearizationParameter ρ (-LinearMap.id : Y →ₗ[ℝ] Y)}
    {h₁ : X → EReal} {h₂ : Y → EReal} {x : ℕ → X} {z y : ℕ → Y}
    {x0 : X} {z0 y0 : Y}
    (h : IsADLPMMTrajectory ρ A (-LinearMap.id) 0 α β h₁ h₂ x z y x0 z0 y0) (k : ℕ) :
    z (k + 1) ∈ prox[((((1 / β : PosReal) : EReal) • h₂))]
      (z k + ((ρ / β : PosReal) : ℝ) • (A (x (k + 1)) - z k + (1 / (ρ : ℝ)) • y k)) := by
  simpa using mem_adlpmm_z_step_linear_composite_iff.mp (h.z_step k)

/-- A linear-composite AD-LPMM trajectory obeys the affine multiplier recursion. -/
theorem y_step_linear_composite
    {ρ : PosReal} {A : X →ₗ[ℝ] Y}
    {α : ADLPMMLinearizationParameter ρ A}
    {β : ADLPMMLinearizationParameter ρ (-LinearMap.id : Y →ₗ[ℝ] Y)}
    {h₁ : X → EReal} {h₂ : Y → EReal} {x : ℕ → X} {z y : ℕ → Y}
    {x0 : X} {z0 y0 : Y}
    (h : IsADLPMMTrajectory ρ A (-LinearMap.id) 0 α β h₁ h₂ x z y x0 z0 y0) (k : ℕ) :
    y (k + 1) = y k + (ρ : ℝ) • (A (x (k + 1)) - z (k + 1)) := by
  simpa using Eq.trans (h.y_step k)
    (admm_multiplier_update_linear_composite_eq ρ A (y k) (x (k + 1)) (z (k + 1)))

end IsADLPMMTrajectory

end

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import ReasLib.Optimization.Algorithms.ADMM.PrimalUpdate
public import ReasLib.Optimization.Proximal.Defs

/-!
# Alternating direction linearized proximal multiplier method

AD-LPMM treats a two-block objective with affine coupling `A x + B z = c`.
Each block takes a proximal step from a point shifted by an adjoint
constraint residual. The second block uses the updated first block, and
the multiplier then adds the penalty-scaled residual using both new
iterates. Admissible linearization parameters dominate the penalty times
the squared operator norm of the corresponding block map.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 15.
-/

@[expose] public section

noncomputable section

universe u v w

section

variable {X : Type u} {Y : Type w}
variable [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The operator-norm lower bound used to linearize an AD-LPMM block. -/
def adlpmm_linearization_bound (ρ : PosReal) (L : X →ₗ[ℝ] Y) : ℝ :=
  (ρ : ℝ) * ‖L.toContinuousLinearMap‖ ^ (2 : ℕ)

variable {Y : Type w}
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- The negative identity map satisfies the non-strict AD-LPMM linearization bound. -/
theorem adlpmm_linearization_bound_neg_id_le (ρ : PosReal) :
    adlpmm_linearization_bound ρ (-LinearMap.id : Y →ₗ[ℝ] Y) ≤ (ρ : ℝ) := by
  change (ρ : ℝ) * ‖(-LinearMap.id : Y →ₗ[ℝ] Y).toContinuousLinearMap‖ ^ (2 : ℕ) ≤ (ρ : ℝ)
  have hnorm : ‖(-LinearMap.id : Y →ₗ[ℝ] Y).toContinuousLinearMap‖ ≤ 1 := by
    change ‖-(ContinuousLinearMap.id ℝ Y)‖ ≤ 1
    simpa using (ContinuousLinearMap.norm_id_le : ‖ContinuousLinearMap.id ℝ Y‖ ≤ 1)
  have hsq : ‖(-LinearMap.id : Y →ₗ[ℝ] Y).toContinuousLinearMap‖ ^ (2 : ℕ) ≤ 1 := by
    nlinarith [hnorm, norm_nonneg ((-LinearMap.id : Y →ₗ[ℝ] Y).toContinuousLinearMap)]
  have hρ : 0 ≤ (ρ : ℝ) := ρ.2.le
  calc
    (ρ : ℝ) * ‖(-LinearMap.id : Y →ₗ[ℝ] Y).toContinuousLinearMap‖ ^ (2 : ℕ)
        ≤ (ρ : ℝ) * 1 := mul_le_mul_of_nonneg_left hsq hρ
    _ = (ρ : ℝ) := by simp

/-- On a nontrivial space, the negative identity has linearization bound exactly `ρ`. -/
@[simp] theorem adlpmm_linearization_bound_neg_id [NontrivialTopology Y] (ρ : PosReal) :
    adlpmm_linearization_bound ρ (-LinearMap.id : Y →ₗ[ℝ] Y) = ρ := by
  have hnorm : ‖(-LinearMap.id : Y →ₗ[ℝ] Y).toContinuousLinearMap‖ = 1 := by
    change ‖-(ContinuousLinearMap.id ℝ Y)‖ = 1
    simpa using (ContinuousLinearMap.norm_id : ‖(ContinuousLinearMap.id ℝ Y)‖ = 1)
  calc
    adlpmm_linearization_bound ρ (-LinearMap.id : Y →ₗ[ℝ] Y) =
        (ρ : ℝ) * ‖(-LinearMap.id : Y →ₗ[ℝ] Y).toContinuousLinearMap‖ ^ (2 : ℕ) := rfl
    _ = (ρ : ℝ) * 1 ^ (2 : ℕ) := by rw [hnorm]
    _ = ρ := by simp

variable {X : Type u} {Y : Type w}
variable [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A positive AD-LPMM linearization parameter dominates the operator-norm bound. -/
abbrev ADLPMMLinearizationParameter (ρ : PosReal) (L : X →ₗ[ℝ] Y) :=
  { τ : PosReal // adlpmm_linearization_bound ρ L ≤ (τ : ℝ) }

namespace ADLPMMLinearizationParameter

/-- Every admissible parameter satisfies its defining lower bound. -/
theorem lower_bound {ρ : PosReal} {L : X →ₗ[ℝ] Y}
    (τ : ADLPMMLinearizationParameter ρ L) :
    adlpmm_linearization_bound ρ L ≤ (τ : ℝ) := τ.2

end ADLPMMLinearizationParameter

end

section XStep

variable {X : Type u} {Z : Type v} {Y : Type w}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
variable [AddCommMonoid Z] [Module ℝ Z]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- The set-valued AD-LPMM proximal update for the `x` block. -/
def adlpmm_x_step (h₁ : X → EReal) (ρ α : PosReal)
    (A : X →ₗ[ℝ] Y) (B : Z →ₗ[ℝ] Y) (c : Y) (xk : X) (zk : Z) (yk : Y) : Set X :=
  prox[((((1 / α : PosReal) : EReal) • h₁))]
    (xk - ((ρ / α : PosReal) : ℝ) •
      A.adjoint (A xk + B zk - c + (1 / (ρ : ℝ)) • yk))

@[simp] theorem mem_adlpmm_x_step_iff {h₁ : X → EReal} {ρ α : PosReal}
    {A : X →ₗ[ℝ] Y} {B : Z →ₗ[ℝ] Y} {c : Y} {xk xNext : X} {zk : Z} {yk : Y} :
    xNext ∈ adlpmm_x_step h₁ ρ α A B c xk zk yk ↔
      xNext ∈ prox[((((1 / α : PosReal) : EReal) • h₁))]
        (xk - ((ρ / α : PosReal) : ℝ) •
          A.adjoint (A xk + B zk - c + (1 / (ρ : ℝ)) • yk)) := Iff.rfl

end XStep

section ZStep

variable [AddCommMonoid X] [Module ℝ X]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- The set-valued AD-LPMM proximal update for the `z` block. -/
def adlpmm_z_step (h₂ : Z → EReal) (ρ β : PosReal)
    (A : X →ₗ[ℝ] Y) (B : Z →ₗ[ℝ] Y) (c : Y) (xNext : X) (zk : Z) (yk : Y) : Set Z :=
  prox[((((1 / β : PosReal) : EReal) • h₂))]
    (zk - ((ρ / β : PosReal) : ℝ) •
      B.adjoint (A xNext + B zk - c + (1 / (ρ : ℝ)) • yk))

@[simp] theorem mem_adlpmm_z_step_iff {h₂ : Z → EReal} {ρ β : PosReal}
    {A : X →ₗ[ℝ] Y} {B : Z →ₗ[ℝ] Y} {c : Y} {xNext : X} {zk zNext : Z} {yk : Y} :
    zNext ∈ adlpmm_z_step h₂ ρ β A B c xNext zk yk ↔
      zNext ∈ prox[((((1 / β : PosReal) : EReal) • h₂))]
        (zk - ((ρ / β : PosReal) : ℝ) •
          B.adjoint (A xNext + B zk - c + (1 / (ρ : ℝ)) • yk)) := Iff.rfl

end ZStep

section Trajectory

variable {X : Type u} {Z : Type v} {Y : Type w}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- An AD-LPMM trajectory records initialization, both proximal step laws, and the multiplier law. -/
structure IsADLPMMTrajectory (ρ : PosReal)
    (A : X →ₗ[ℝ] Y) (B : Z →ₗ[ℝ] Y) (c : Y)
    (α : ADLPMMLinearizationParameter ρ A)
    (β : ADLPMMLinearizationParameter ρ B)
    (h₁ : X → EReal) (h₂ : Z → EReal)
    (x : ℕ → X) (z : ℕ → Z) (y : ℕ → Y)
    (x0 : X) (z0 : Z) (y0 : Y) : Prop where
  x_zero : x 0 = x0
  z_zero : z 0 = z0
  y_zero : y 0 = y0
  x_step (k : ℕ) : x (k + 1) ∈ adlpmm_x_step h₁ ρ α A B c (x k) (z k) (y k)
  z_step (k : ℕ) : z (k + 1) ∈ adlpmm_z_step h₂ ρ β A B c (x (k + 1)) (z k) (y k)
  y_step (k : ℕ) : y (k + 1) = admm_multiplier_update ρ A B c (y k) (x (k + 1)) (z (k + 1))

/-- The initial values recorded by an AD-LPMM trajectory. -/
def IsADLPMMTrajectory.initial_state
    {ρ : PosReal}
    {A : X →ₗ[ℝ] Y} {B : Z →ₗ[ℝ] Y} {c : Y}
    {α : ADLPMMLinearizationParameter ρ A}
    {β : ADLPMMLinearizationParameter ρ B}
    {h₁ : X → EReal} {h₂ : Z → EReal}
    {x : ℕ → X} {z : ℕ → Z} {y : ℕ → Y}
    (x0 : X) (z0 : Z) (y0 : Y)
    (_ : IsADLPMMTrajectory ρ A B c α β h₁ h₂ x z y x0 z0 y0) : X × Z × Y :=
  (x0, z0, y0)

end Trajectory

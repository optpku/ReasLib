/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import ReasLib.Optimization.Algorithms.ADMM.PrimalUpdate
public import ReasLib.Order.Minimizer

/-!
# Proximal ADMM updates

Each primal block objective adds a quadratic form centered at that block's
previous iterate to the shifted ADMM objective. The first minimization uses
the previous second block, and the second minimization uses the new first
block. Both use the previous multiplier.

`IsADPMMTrajectory` records the initial values, global minimization of the
two proximal subproblems, and the affine multiplier update using the new
constraint residual.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 15.
-/

@[expose] public section

noncomputable section

universe u v w

section

variable {X : Type u} {Z : Type v} {Y : Type w}
variable [AddCommGroup X] [Module ℝ X]
variable [AddCommGroup Z] [Module ℝ Z]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The proximal ADMM `x`-block objective with quadratic-form penalty around the current iterate. -/
def ad_pmm_x_update_objective
    (ρ : PosReal) (h₁ : X → EReal)
    (A : X →ₗ[ℝ] Y) (B : Z →ₗ[ℝ] Y) (c : Y) (zk : Z) (yk : Y)
    (G : QuadraticForm ℝ X) (xk : X) : X → EReal :=
  fun x ↦ admm_primal_update_objective ρ h₁ (0 : Z → EReal) A B c yk (x, zk) +
    ((((1 / 2 : ℝ) * G (x - xk) : ℝ) : EReal))

/-- Evaluation of the proximal ADMM `x`-block objective. -/
@[simp] theorem ad_pmm_x_update_objective_apply
    (ρ : PosReal) (h₁ : X → EReal)
    (A : X →ₗ[ℝ] Y) (B : Z →ₗ[ℝ] Y) (c : Y) (zk : Z) (yk : Y)
    (G : QuadraticForm ℝ X) (xk : X) (x : X) :
    ad_pmm_x_update_objective ρ h₁ A B c zk yk G xk x =
      h₁ x + ((((ρ : ℝ) / 2) * ‖A x + B zk - c + (1 / (ρ : ℝ)) • yk‖ ^ (2 : ℕ) : ℝ) : EReal) +
        ((((1 / 2 : ℝ) * G (x - xk) : ℝ) : EReal)) := by
  simp [ad_pmm_x_update_objective]

/-- The set of global minimizers for the proximal ADMM `x`-block objective. -/
abbrev ad_pmm_x_update_argmin
    (ρ : PosReal) (h₁ : X → EReal)
    (A : X →ₗ[ℝ] Y) (B : Z →ₗ[ℝ] Y) (c : Y) (zk : Z) (yk : Y)
    (G : QuadraticForm ℝ X) (xk : X) : Set X :=
  unconstrained_problem_solutions (ad_pmm_x_update_objective ρ h₁ A B c zk yk G xk)

/-- Membership in the proximal ADMM `x`-block minimizer set is global minimality. -/
@[simp] theorem mem_ad_pmm_x_update_argmin_iff
    {ρ : PosReal} {h₁ : X → EReal}
    {A : X →ₗ[ℝ] Y} {B : Z →ₗ[ℝ] Y} {c : Y} {zk : Z} {yk : Y}
    {G : QuadraticForm ℝ X} {xk : X} {xNext : X} :
    xNext ∈ ad_pmm_x_update_argmin ρ h₁ A B c zk yk G xk ↔
      IsMinOn (ad_pmm_x_update_objective ρ h₁ A B c zk yk G xk) Set.univ xNext :=
  mem_unconstrained_problem_solutions_iff

/-- The proximal ADMM `z`-block objective with quadratic-form penalty around the current iterate. -/
def ad_pmm_z_update_objective
    (ρ : PosReal) (h₂ : Z → EReal)
    (A : X →ₗ[ℝ] Y) (B : Z →ₗ[ℝ] Y) (c : Y) (xNext : X) (yk : Y)
    (Q : QuadraticForm ℝ Z) (zk : Z) : Z → EReal :=
  fun z ↦ admm_primal_update_objective ρ (0 : X → EReal) h₂ A B c yk (xNext, z) +
    ((((1 / 2 : ℝ) * Q (z - zk) : ℝ) : EReal))

/-- Evaluation of the proximal ADMM `z`-block objective. -/
@[simp] theorem ad_pmm_z_update_objective_apply
    (ρ : PosReal) (h₂ : Z → EReal)
    (A : X →ₗ[ℝ] Y) (B : Z →ₗ[ℝ] Y) (c : Y) (xNext : X) (yk : Y)
    (Q : QuadraticForm ℝ Z) (zk : Z) (z : Z) :
    ad_pmm_z_update_objective ρ h₂ A B c xNext yk Q zk z =
      h₂ z + ((((ρ : ℝ) / 2) * ‖A xNext + B z - c + (1 / (ρ : ℝ)) • yk‖ ^ (2 : ℕ) : ℝ) : EReal) +
        ((((1 / 2 : ℝ) * Q (z - zk) : ℝ) : EReal)) := by
  simp [ad_pmm_z_update_objective]

/-- The set of global minimizers for the proximal ADMM `z`-block objective. -/
abbrev ad_pmm_z_update_argmin
    (ρ : PosReal) (h₂ : Z → EReal)
    (A : X →ₗ[ℝ] Y) (B : Z →ₗ[ℝ] Y) (c : Y) (xNext : X) (yk : Y)
    (Q : QuadraticForm ℝ Z) (zk : Z) : Set Z :=
  unconstrained_problem_solutions (ad_pmm_z_update_objective ρ h₂ A B c xNext yk Q zk)

/-- Membership in the proximal ADMM `z`-block minimizer set is global minimality. -/
@[simp] theorem mem_ad_pmm_z_update_argmin_iff
    {ρ : PosReal} {h₂ : Z → EReal}
    {A : X →ₗ[ℝ] Y} {B : Z →ₗ[ℝ] Y} {c : Y} {xNext : X} {yk : Y}
    {Q : QuadraticForm ℝ Z} {zk : Z} {zNext : Z} :
    zNext ∈ ad_pmm_z_update_argmin ρ h₂ A B c xNext yk Q zk ↔
      IsMinOn (ad_pmm_z_update_objective ρ h₂ A B c xNext yk Q zk) Set.univ zNext :=
  mem_unconstrained_problem_solutions_iff

/-- A trajectory records initial iterates, proximal minimization laws, and multiplier updates. -/
structure IsADPMMTrajectory
    (ρ : PosReal) (h₁ : X → EReal) (h₂ : Z → EReal)
    (A : X →ₗ[ℝ] Y) (B : Z →ₗ[ℝ] Y) (c : Y)
    (G : QuadraticForm ℝ X) (Q : QuadraticForm ℝ Z)
    (x0 : X) (z0 : Z) (y0 : Y)
    (x : ℕ → X) (z : ℕ → Z) (y : ℕ → Y) : Prop where
  x_zero : x 0 = x0
  z_zero : z 0 = z0
  y_zero : y 0 = y0
  x_step (k : ℕ) : x (k + 1) ∈ ad_pmm_x_update_argmin ρ h₁ A B c (z k) (y k) G (x k)
  z_step (k : ℕ) : z (k + 1) ∈ ad_pmm_z_update_argmin ρ h₂ A B c (x (k + 1)) (y k) Q (z k)
  y_step (k : ℕ) : y (k + 1) = admm_multiplier_update ρ A B c (y k) (x (k + 1)) (z (k + 1))

/-- Construct an AD-PMM trajectory from its prescribed initial values and update laws. -/
def IsADPMMTrajectory.of_laws
    (ρ : PosReal) (h₁ : X → EReal) (h₂ : Z → EReal)
    (A : X →ₗ[ℝ] Y) (B : Z →ₗ[ℝ] Y) (c : Y)
    (G : QuadraticForm ℝ X) (Q : QuadraticForm ℝ Z)
    (x0 : X) (z0 : Z) (y0 : Y)
    (x : ℕ → X) (z : ℕ → Z) (y : ℕ → Y)
    (x_zero : x 0 = x0) (z_zero : z 0 = z0) (y_zero : y 0 = y0)
    (x_step : ∀ k : ℕ,
      x (k + 1) ∈ ad_pmm_x_update_argmin ρ h₁ A B c (z k) (y k) G (x k))
    (z_step : ∀ k : ℕ,
      z (k + 1) ∈ ad_pmm_z_update_argmin ρ h₂ A B c (x (k + 1)) (y k) Q (z k))
    (y_step : ∀ k : ℕ,
      y (k + 1) = admm_multiplier_update ρ A B c (y k) (x (k + 1)) (z (k + 1))) :
    IsADPMMTrajectory ρ h₁ h₂ A B c G Q x0 z0 y0 x z y :=
  { x_zero := x_zero
    z_zero := z_zero
    y_zero := y_zero
    x_step := x_step
    z_step := z_step
    y_step := y_step }

namespace IsADPMMTrajectory

/-- Initial values of an AD-PMM trajectory. -/
theorem zero {ρ : PosReal} {h₁ : X → EReal} {h₂ : Z → EReal}
    {A : X →ₗ[ℝ] Y} {B : Z →ₗ[ℝ] Y} {c : Y} {G : QuadraticForm ℝ X} {Q : QuadraticForm ℝ Z}
    {x0 : X} {z0 : Z} {y0 : Y} {x : ℕ → X} {z : ℕ → Z} {y : ℕ → Y}
    (h : IsADPMMTrajectory ρ h₁ h₂ A B c G Q x0 z0 y0 x z y) :
    x 0 = x0 ∧ z 0 = z0 ∧ y 0 = y0 := ⟨h.x_zero, h.z_zero, h.y_zero⟩

/-- Per-iteration minimization and multiplier laws of an AD-PMM trajectory. -/
theorem step {ρ : PosReal} {h₁ : X → EReal} {h₂ : Z → EReal}
    {A : X →ₗ[ℝ] Y} {B : Z →ₗ[ℝ] Y} {c : Y} {G : QuadraticForm ℝ X} {Q : QuadraticForm ℝ Z}
    {x0 : X} {z0 : Z} {y0 : Y} {x : ℕ → X} {z : ℕ → Z} {y : ℕ → Y}
    (h : IsADPMMTrajectory ρ h₁ h₂ A B c G Q x0 z0 y0 x z y) (k : ℕ) :
    x (k + 1) ∈ ad_pmm_x_update_argmin ρ h₁ A B c (z k) (y k) G (x k) ∧
      z (k + 1) ∈ ad_pmm_z_update_argmin ρ h₂ A B c (x (k + 1)) (y k) Q (z k) ∧
      y (k + 1) = admm_multiplier_update ρ A B c (y k) (x (k + 1)) (z (k + 1)) :=
  ⟨h.x_step k, h.z_step k, h.y_step k⟩

end IsADPMMTrajectory
end
end

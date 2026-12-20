/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Lean.PrivateAccess
public import ReasLib.Optimization.Duality.AugmentedLagrangian

/-!
# The relaxed two-block ADMM scheme

An ADMM orbit alternates exact minimization of the augmented Lagrangian in
two blocks, using the newly computed first block in the second minimization.
The multiplier then advances by the equality residual scaled by the penalty
and relaxation parameters.

The KKT predicate records equality feasibility and the two subgradient
conditions obtained by pulling the multiplier back along the constraint maps.
The quadratic potential measures the multiplier error, the second-block image
error, and the combined constraint image error relative to a comparison triple.
-/

@[expose] public section

section
noncomputable section
open Set InnerProductSpace
namespace ADMM
section Orbit
variable {E₁ E₂ F : Type*}
variable [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
variable [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]
/- Sequential exact block minimization followed by a relaxed multiplier update.
The second block uses the updated first block. Regularity, parameter restrictions
and existence of a KKT point are hypotheses of theorems, not part of the orbit. -/
def IsOrbit (f₁ : E₁ → ℝ) (f₂ : E₂ → ℝ)
    (A₁ : E₁ →L[ℝ] F) (A₂ : E₂ →L[ℝ] F) (b : F) (ρ τ : ℝ)
    (x₁ : ℕ → E₁) (x₂ : ℕ → E₂) (y : ℕ → F) : Prop :=
  (∀ k, IsMinOn (augmentedLagrangian f₁ (fun u => A₁ u + A₂ (x₂ k) - b)
    (toDualMap ℝ F (y k)) ρ) univ (x₁ (k+1))) ∧
  (∀ k, IsMinOn (augmentedLagrangian f₂ (fun u => A₁ (x₁ (k+1)) + A₂ u - b)
    (toDualMap ℝ F (y k)) ρ) univ (x₂ (k+1))) ∧
  (∀ k, y (k+1) = y k + (τ*ρ) • (A₁ (x₁ (k+1)) + A₂ (x₂ (k+1)) - b))
end Orbit
section KKT
variable {E₁ E₂ F : Type*}
variable [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
variable [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
/- Continuous-dual support and feasibility conditions for a separable equality
constrained problem. No convexity, inner product, or completeness is required to
state these conditions. -/
def IsKKT (f₁ : E₁ → ℝ) (f₂ : E₂ → ℝ)
    (A₁ : E₁ →L[ℝ] F) (A₂ : E₂ →L[ℝ] F) (b : F)
    (a₁ : E₁) (a₂ : E₂) (ℓ : F →L[ℝ] ℝ) : Prop :=
  -(ℓ.comp A₁) ∈ subdifferentialAt f₁ a₁ ∧
  -(ℓ.comp A₂) ∈ subdifferentialAt f₂ a₂ ∧ A₁ a₁ + A₂ a₂ = b
end KKT
section Potential
variable {E₁ E₂ F : Type*}
variable [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
variable [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
/- The standard ADMM quadratic potential centered at a comparison triple.
Parameter restrictions and the KKT property of the center are separate hypotheses. -/
def potential (A₁ : E₁ →L[ℝ] F) (A₂ : E₂ →L[ℝ] F) (ρ τ : ℝ)
    (a₁ : E₁) (a₂ : E₂) (yStar : F) (u : E₁) (v : E₂) (y : F) : ℝ :=
  1/(τ*ρ)*‖y-yStar‖^2 + ρ*‖A₂ (v-a₂)‖^2 +
    max (1-τ) (1-1/τ)*ρ*‖A₁ (u-a₁)+A₂ (v-a₂)‖^2
end Potential
end ADMM

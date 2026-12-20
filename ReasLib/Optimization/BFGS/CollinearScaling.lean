/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Linarith

/-!
# Collinear scaling for inverse BFGS

`collinearScalingBFGSMatrixUpdate` multiplies the inverse BFGS update for a secant pair
by the square of the scaling factor. `BFGS.CollinearScaling.Trajectory` records the
line-search parameters, scaled secant vectors, and inverse Hessian approximations
along a run of the algorithm.

The trajectory lemmas show that the line-search denominator is positive, identify the
objective value at the next iterate, and prove that the scaling factor is nonzero.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 6.
-/

@[expose] public section

noncomputable section

variable {n : ℕ}

/-- The matrix update
`C_{k+1} = γ_k² [((I - s_k y_kᵀ / (s_kᵀ y_k)) C_k (I - y_k s_kᵀ / (s_kᵀ y_k))) +
  s_k s_kᵀ / (s_kᵀ y_k)]`
scales the inverse-BFGS update by `γ_k²`, using total real inversion for the curvature. -/
def collinearScalingBFGSMatrixUpdate
    (γk : ℝ) (Ck : Matrix (Fin n) (Fin n) ℝ)
    (sk yk : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  let curvature := dotProduct (WithLp.ofLp sk) (WithLp.ofLp yk)
  γk ^ 2 •
    (((1 : Matrix (Fin n) (Fin n) ℝ) - curvature⁻¹ • Matrix.vecMulVec (WithLp.ofLp sk) (WithLp.ofLp yk)) * Ck *
        ((1 : Matrix (Fin n) (Fin n) ℝ) - curvature⁻¹ • Matrix.vecMulVec (WithLp.ofLp yk) (WithLp.ofLp sk)) +
      curvature⁻¹ • Matrix.vecMulVec (WithLp.ofLp sk) (WithLp.ofLp sk))

namespace BFGS.CollinearScaling

/-- The collinear scaling line-search bound is the cap `αMax`, clipped at `-1 / δ` when `δ < 0`. -/
def alphaUpperBound (δ αMax : ℝ) : ℝ :=
  if δ < 0 then min αMax (-(1 / δ)) else αMax

/-- The step `s_k = -(α_k / (1 + α_k δ_k)) C_k g_k` used by the collinear scaling BFGS
algorithm. The formula uses total real division. -/
def step
    (α δ : ℝ) (C : Matrix (Fin n) (Fin n) ℝ) (g : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  -((α / (1 + α * δ)) • Matrix.toLpLin 2 2 C g)

/-- The line-search objective `φ(α) = f(x_k - (α / (1 + α δ_k)) C_k g_k)` from the collinear
scaling BFGS algorithm. -/
def lineSearchFunction
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (xk : EuclideanSpace ℝ (Fin n)) (δk : ℝ)
    (Ck : Matrix (Fin n) (Fin n) ℝ) (gk : EuclideanSpace ℝ (Fin n)) : ℝ → ℝ :=
  fun α ↦ f (xk + step α δk Ck gk)

/-- Evaluating the collinear-scaling line-search objective gives the formula
`f(x_k - (α / (1 + α δ_k)) C_k g_k)`. -/
theorem lineSearchFunction_apply
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (xk : EuclideanSpace ℝ (Fin n)) (δk : ℝ)
    (Ck : Matrix (Fin n) (Fin n) ℝ) (gk : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    lineSearchFunction f xk δk Ck gk α =
      f (xk - (α / (1 + α * δk)) • Matrix.toLpLin 2 2 Ck gk) := by
  simp [lineSearchFunction, step, sub_eq_add_neg]

/-- The scalar `ρ_k² = (f_k - f_{k+1})² - (g_{k+1}ᵀ s_k) (g_kᵀ s_k)` appearing in the
collinear scaling BFGS algorithm. -/
def rhoSq
    (fk fkNext : ℝ) (gkNext gk sk : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (fk - fkNext) ^ 2 -
    dotProduct (WithLp.ofLp gkNext) (WithLp.ofLp sk) * dotProduct (WithLp.ofLp gk) (WithLp.ofLp sk)

/-- The scalar `γ_k = -(g_kᵀ s_k) / (f_k - f_{k+1} + ρ_k)` from the collinear scaling BFGS
update, using total real division. -/
def gamma (gk sk : EuclideanSpace ℝ (Fin n)) (fk fkNext ρk : ℝ) : ℝ :=
  -dotProduct (WithLp.ofLp gk) (WithLp.ofLp sk) / (fk - fkNext + ρk)

/-- The vector `y_k = γ_k g_{k+1} - g_k / γ_k` used in the collinear scaling BFGS update. The inverse of `γ_k` is total. -/
def secantVector
    (γk : ℝ) (gk gkNext : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  γk • gkNext - γk⁻¹ • gk

/-- The update
`δ_{k+1} = -((1 - γ_k) g_kᵀ C_{k+1} g_{k+1}) / (γ_k g_kᵀ s_k)`
for the next scaling parameter, using total real division. -/
def deltaUpdate
    (γk : ℝ) (gk sk : EuclideanSpace ℝ (Fin n)) (CkNext : Matrix (Fin n) (Fin n) ℝ)
    (gkNext : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -((1 - γk) * dotProduct (WithLp.ofLp gk) (WithLp.ofLp (Matrix.toLpLin 2 2 CkNext gkNext))) /
    (γk * dotProduct (WithLp.ofLp gk) (WithLp.ofLp sk))

/-- A collinear scaling inverse-BFGS trajectory for `f` on `ℝ^n` records a positive-definite
initial matrix `C₀`, an initial point `x₀`, a positive initial scaling `δ₀`, and a positive
line-search cap `αMax`. It records sequences of matrices, iterates, objective values, gradients,
line-search parameters, steps, auxiliary scalars `ρ` and `γ`, secant vectors, and scalings.
At every index the chosen parameter lies in the open interval defined by `alphaUpperBound`.
The laws record the step and iterate, value and gradient evaluation, strict descent, the
discriminant equation with `ρ > 0`, and the `γ`, secant, matrix, and scaling updates with
nonzero directional and secant pairings. -/
structure Trajectory
    (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ) where
  C0 : Matrix (Fin n) (Fin n) ℝ
  x0 : EuclideanSpace ℝ (Fin n)
  δ0 : ℝ
  αMax : ℝ
  C : ℕ → Matrix (Fin n) (Fin n) ℝ
  x : ℕ → EuclideanSpace ℝ (Fin n)
  fVal : ℕ → ℝ
  g : ℕ → EuclideanSpace ℝ (Fin n)
  α : ℕ → ℝ
  s : ℕ → EuclideanSpace ℝ (Fin n)
  ρ : ℕ → ℝ
  γ : ℕ → ℝ
  y : ℕ → EuclideanSpace ℝ (Fin n)
  δ : ℕ → ℝ
  C0_posDef : C0.PosDef
  δ0_pos : 0 < δ0
  αMax_pos : 0 < αMax
  C_zero : C 0 = C0
  x_zero : x 0 = x0
  δ_zero : δ 0 = δ0
  value_eq : ∀ k : ℕ, fVal k = f (x k)
  hasGradientAt : ∀ k : ℕ, HasGradientAt f (g k) (x k)
  alpha_mem :
    ∀ k : ℕ, α k ∈ Set.Ioo (0 : ℝ) (alphaUpperBound (δ k) αMax)
  step_eq : ∀ k : ℕ, s k = step (α k) (δ k) (C k) (g k)
  iterate_eq : ∀ k : ℕ, x (k + 1) = x k + s k
  rho_sq_eq :
    ∀ k : ℕ, ρ k ^ 2 = rhoSq (fVal k) (fVal (k + 1)) (g (k + 1)) (g k) (s k)
  rho_pos : ∀ k : ℕ, 0 < ρ k
  value_strict_decrease : ∀ k : ℕ, fVal (k + 1) < fVal k
  gamma_eq :
    ∀ k : ℕ, γ k = gamma (g k) (s k) (fVal k) (fVal (k + 1)) (ρ k)
  directionalDerivative_ne_zero : ∀ k : ℕ, dotProduct (WithLp.ofLp (g k)) (WithLp.ofLp (s k)) ≠ 0
  y_eq : ∀ k : ℕ, y k = secantVector (γ k) (g k) (g (k + 1))
  secant_pairing_ne_zero : ∀ k : ℕ, dotProduct (WithLp.ofLp (s k)) (WithLp.ofLp (y k)) ≠ 0
  matrix_update_eq :
    ∀ k : ℕ, C (k + 1) = collinearScalingBFGSMatrixUpdate (γ k) (C k) (s k) (y k)
  delta_update_eq :
    ∀ k : ℕ, δ (k + 1) = deltaUpdate (γ k) (g k) (s k) (C (k + 1)) (g (k + 1))

namespace Trajectory

variable {f : EuclideanSpace ℝ (Fin n) → ℝ}

/-- The sequence of points visited by a collinear scaling BFGS trajectory. -/
def iterates (A : Trajectory n f) : ℕ → EuclideanSpace ℝ (Fin n) :=
  A.x

/-- The line-search upper bound `ᾱ_k` attached to the current scaling parameter `δ_k`. -/
def alphaUpperBound (A : Trajectory n f) (k : ℕ) : ℝ :=
  CollinearScaling.alphaUpperBound (A.δ k) A.αMax

/-- The line-search objective `φ_k(α)` attached to the `k`-th iterate. -/
def lineSearchFunction (A : Trajectory n f) (k : ℕ) : ℝ → ℝ :=
  CollinearScaling.lineSearchFunction f (A.x k) (A.δ k) (A.C k) (A.g k)

/-- The recorded line-search parameter `α_k` lies in the open interval `(0, ᾱ_k)`. -/
theorem alpha_mem_alphaUpperBound
    (A : Trajectory n f) (k : ℕ) :
    A.α k ∈ Set.Ioo (0 : ℝ) (A.alphaUpperBound k) := by
  simpa [alphaUpperBound] using A.alpha_mem k

/-- The open line-search interval condition implies that the denominator `1 + α_k δ_k` is positive. -/
theorem lineSearchDenom_pos
    (A : Trajectory n f) (k : ℕ) :
    0 < 1 + A.α k * A.δ k := by
  rcases A.alpha_mem_alphaUpperBound k with ⟨hα_pos, hα_lt⟩
  by_cases hδ : A.δ k < 0
  · rw [alphaUpperBound, CollinearScaling.alphaUpperBound, ite_eq_left hδ] at hα_lt
    have hα_lt_bound : A.α k < -(1 / A.δ k) :=
      (lt_min_iff.mp hα_lt).2
    have hmul : -1 < A.α k * A.δ k := by
      simpa only [neg_mul, div_mul_cancel₀ _ (ne_of_lt hδ)] using
        mul_lt_mul_of_neg_right hα_lt_bound hδ
    linarith
  · exact add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg hα_pos.le (le_of_not_gt hδ))

/-- Evaluating the `k`-th line-search objective gives the formula
`f(x_k - (α / (1 + α δ_k)) C_k g_k)`. -/
theorem lineSearchFunction_apply
    (A : Trajectory n f) (k : ℕ) (α : ℝ) :
    A.lineSearchFunction k α =
      f (A.x k - (α / (1 + α * A.δ k)) • Matrix.toLpLin 2 2 (A.C k) (A.g k)) := by
  simpa [lineSearchFunction] using
    CollinearScaling.lineSearchFunction_apply f (A.x k) (A.δ k) (A.C k) (A.g k) α

/-- Evaluating `φ_k` at the selected parameter `α_k` gives the next objective value formula. -/
theorem lineSearchFunction_at_alpha
    (A : Trajectory n f) (k : ℕ) :
    A.lineSearchFunction k (A.α k) = f (A.x (k + 1)) := by
  calc
    A.lineSearchFunction k (A.α k)
      = f (A.x k + step (A.α k) (A.δ k) (A.C k) (A.g k)) := by
          rfl
    _ = f (A.x k + A.s k) := by
          simpa using
            congrArg (fun t : EuclideanSpace ℝ (Fin n) ↦ f (A.x k + t)) (A.step_eq k).symm
    _ = f (A.x (k + 1)) := by
          simpa using congrArg f (A.iterate_eq k).symm

/-- The recorded next objective value is the line-search objective evaluated at `α_k`. -/
theorem fVal_succ_eq_lineSearchFunction
    (A : Trajectory n f) (k : ℕ) :
    A.fVal (k + 1) = A.lineSearchFunction k (A.α k) := by
  calc
    A.fVal (k + 1) = f (A.x (k + 1)) := A.value_eq (k + 1)
    _ = A.lineSearchFunction k (A.α k) := (A.lineSearchFunction_at_alpha k).symm

/-- The scaling factor `γ_k` is nonzero by strict descent, positivity of `ρ_k`, and the
nonzero directional pairing. -/
theorem gamma_ne_zero
    (A : Trajectory n f) (k : ℕ) :
    A.γ k ≠ 0 := by
  have hdenom_pos : 0 < A.fVal k - A.fVal (k + 1) + A.ρ k := by
    linarith [A.value_strict_decrease k, A.rho_pos k]
  rw [A.gamma_eq k, gamma]
  exact div_ne_zero (neg_ne_zero.mpr (A.directionalDerivative_ne_zero k)) (ne_of_gt hdenom_pos)

end Trajectory

end BFGS.CollinearScaling

end

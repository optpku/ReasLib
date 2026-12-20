/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.LeastSquares.LevenbergMarquardt
public import ReasLib.Optimization.LineSearch.ArmijoBacktracking

/-!
# Scaled Levenberg–Marquardt with Armijo backtracking

A scaled Levenberg–Marquardt run uses positive damping and a positive
diagonal scaling matrix at each iterate, making its regularized normal
matrix positive definite. The step length is the first trial accepted by
the Armijo decrease test in the geometric sequence starting at one. The
iterate advances by that length times the scaled direction.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Section 7.3.
-/

@[expose] public section

noncomputable section

namespace LevenbergMarquardt

variable {m n : ℕ}

/-- A scaled Levenberg–Marquardt Armijo run uses fixed search parameters `β` and `σ`.
At each iterate `x k`, the damping parameter `μ k` is positive and `D (x k)` is diagonal
with strictly positive entries, so the regularized normal matrix is positive definite.
The step length `α k = β ^ mIndex k` is the first accepted geometric Armijo trial starting
at one, using the scaled direction and `g (x k)`. The next iterate adds this step length
times the scaled direction to `x k`. -/
structure ArmijoRun
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (J : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (D : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (μ α : ℕ → ℝ) (mIndex : ℕ → ℕ) where
  β : ℝ
  σ : ℝ
  mu_pos : ∀ k : ℕ, 0 < μ k
  damping_diagonal_posDef :
    ∀ k : ℕ, Matrix.IsPositiveDefiniteDiagonalMatrix (D (x k))
  step_length :
    ∀ k : ℕ, α k = β ^ mIndex k
  armijoIndex :
    ∀ k : ℕ,
      IsArmijoIndex f (x k)
        (scaledLevenbergMarquardtDirection J r D (μ k) (x k))
        (g (x k))
        β σ 1 (mIndex k)
  update_eq :
    ∀ k : ℕ,
      x (k + 1) =
        x k + α k • scaledLevenbergMarquardtDirection J r D (μ k) (x k)

namespace ArmijoRun

variable
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {J : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ}
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {μ α : ℕ → ℝ} {mIndex : ℕ → ℕ}

/-- The accepted step length at stage `k` is the geometric trial with exponent `mIndex k`. -/
def acceptedStepLength
    (run : ArmijoRun f g J r D x μ α mIndex) (k : ℕ) : ℝ :=
  run.β ^ mIndex k

/-- The accepted geometric trial length equals the specified step length `α k`. -/
theorem acceptedStepLength_eq
    (run : ArmijoRun f g J r D x μ α mIndex) (k : ℕ) :
    run.acceptedStepLength k = α k :=
  (run.step_length k).symm

/-- The Armijo parameter bounds carried by the run data can be recovered at every stage. -/
theorem armijoParameters
    (run : ArmijoRun f g J r D x μ α mIndex)
    (k : ℕ) :
    ArmijoParameters run.β run.σ 1 :=
  (run.armijoIndex k).toArmijoParameters

/-- The accepted exponent `m_k` satisfies the Armijo sufficient-decrease test. -/
theorem acceptsAtExponent
    (run : ArmijoRun f g J r D x μ α mIndex)
    (k : ℕ) :
    armijoAcceptsAtExponent
      f (x k)
      (scaledLevenbergMarquardtDirection J r D (μ k) (x k))
      (g (x k))
      run.β run.σ 1 (mIndex k) :=
  (run.armijoIndex k).accepts

/-- The Armijo exponent stored by the run data is the least accepted exponent. -/
theorem isLeastAcceptedExponent
    (run : ArmijoRun f g J r D x μ α mIndex)
    (k : ℕ) :
    IsLeast
      {j : ℕ |
        armijoAcceptsAtExponent
          f (x k)
          (scaledLevenbergMarquardtDirection J r D (μ k) (x k))
          (g (x k))
          run.β run.σ 1 j}
      (mIndex k) :=
  (run.armijoIndex k).isLeastAcceptedExponent

/-- Every scaled Levenberg-Marquardt step in the run has a positive definite regularized normal
matrix. -/
theorem normalMatrix_posDef
    (run : ArmijoRun f g J r D x μ α mIndex)
    (k : ℕ) :
    (Matrix.regularizedNormal (J (x k)) (D (x k)) (μ k)).PosDef :=
  Matrix.regularizedNormal_posDef
    (J (x k)) (D (x k)) (run.damping_diagonal_posDef k) (run.mu_pos k)

end ArmijoRun

end LevenbergMarquardt

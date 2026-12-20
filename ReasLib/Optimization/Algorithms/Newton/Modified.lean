/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import ReasLib.LinearAlgebra.Matrix.ModifiedCholesky
public import ReasLib.Optimization.LineSearch.Step

/-!
# Modified Newton iteration with diagonal correction

A modified Newton run uses a Gill–Murray modified Cholesky factorization
to supply a diagonal correction to the Hessian. The corrected matrix is
positive definite, and the search direction solves its linear system
with the negative gradient as the right-hand side.

The run records the safeguard and the shift associated with the
correction. An exact line search along the nonnegative ray selects the
step along the computed direction.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming* (2006), Chapter 3.
-/

public section

noncomputable section

open scoped Gradient

namespace Newton

variable {n : ℕ}

/-- A modified Newton run for an objective `f` starts at `x 0 = x0` and records iterates
`x k`, gradients `g k`, directions `d k`, and step sizes `α k`. At each iterate, `g k`
is the gradient of `f` and the symmetric matrix `G k` represents the derivative of that
gradient. The Gill–Murray modified Cholesky factorization uses a positive safeguard
parameter `δ k` and supplies a nonnegative diagonal correction `E_k` and a pivot-order
factorization of the corrected Hessian `Ḡ_k = G_k + E_k`.

The shift is zero when the correction vanishes and equals `min (b₁, b₂)` when the
correction is nonzero. It is zero for a positive-definite Hessian and strictly positive
otherwise. The corrected Hessian is positive definite, and the direction solves
`Ḡ_k d_k = -g_k` in coordinates. The step size `α k` minimizes
`a ↦ f (x k + a • d k)` on the nonnegative ray, and
`x (k + 1) = x k + α k • d k`. -/
structure ModifiedRun (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ) where
  x0 : EuclideanSpace ℝ (Fin n)
  x : ℕ → EuclideanSpace ℝ (Fin n)
  g : ℕ → EuclideanSpace ℝ (Fin n)
  modifiedCholesky : ℕ → ModifiedCholeskyFactorization n
  ν : ℕ → ℝ
  d : ℕ → EuclideanSpace ℝ (Fin n)
  α : ℕ → ℝ
  x_zero : x 0 = x0
  hasGradientAt : ∀ k : ℕ, HasGradientAt f (g k) (x k)
  hessian :
    ∀ k : ℕ,
      HasFDerivAt (∇ f)
        ((Matrix.toEuclideanCLM :
            Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ]
              EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
          ((modifiedCholesky k).G))
        (x k)
  shift_eq_zero_of_correction_eq_zero :
    ∀ k : ℕ,
      (modifiedCholesky k).correctionMatrix = 0 → ν k = 0
  shift_eq_min_of_correction_ne_zero :
    ∀ k : ℕ,
      (modifiedCholesky k).correctionMatrix ≠ 0 →
        ν k = min
          (modifiedCholesky k).shiftUpperBound1
          (modifiedCholesky k).shiftUpperBound2
  shift_eq_zero_of_posDef : ∀ k : ℕ, ((modifiedCholesky k).G).PosDef → ν k = 0
  shift_pos_of_not_posDef : ∀ k : ℕ, ¬ ((modifiedCholesky k).G).PosDef → 0 < ν k
  corrected_posDef : ∀ k : ℕ, ((modifiedCholesky k).correctedMatrix).PosDef
  linearSystem :
    ∀ k : ℕ,
      ((modifiedCholesky k).correctedMatrix).mulVec (d k).ofLp = -(g k).ofLp
  exactLineSearch : ∀ k : ℕ, IsExactLineSearchStepOnNonnegativeRay f (x k) (d k) (α k)
  update : ∀ k : ℕ, x (k + 1) = x k + α k • d k

namespace ModifiedRun

variable {f : EuclideanSpace ℝ (Fin n) → ℝ}

/-- The sequence of iterates recorded by a modified Newton run. -/
@[expose] def iterates (A : ModifiedRun n f) : ℕ → EuclideanSpace ℝ (Fin n) :=
  A.x

/-- Evaluating the iterate map at step `k` returns the stored iterate `x k`. -/
@[simp] theorem iterates_apply (A : ModifiedRun n f) (k : ℕ) :
    A.iterates k = A.x k :=
  rfl

/-- The explicit Hessian matrix `G_k` recorded at step `k`. -/
abbrev G (A : ModifiedRun n f) (k : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (A.modifiedCholesky k).G

/-- The safeguard parameter `δ_k` attached to the step-`k` modified Cholesky factorization. -/
abbrev δ (A : ModifiedRun n f) (k : ℕ) : ℝ :=
  (A.modifiedCholesky k).δ

/-- The diagonal correction matrix `E_k` attached to the step-`k` modified Cholesky
factorization. -/
abbrev correctionMatrix (A : ModifiedRun n f) (k : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (A.modifiedCholesky k).correctionMatrix

/-- The corrected Hessian matrix `Ḡ_k = G_k + E_k` attached to step `k`. -/
abbrev correctedMatrix (A : ModifiedRun n f) (k : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (A.modifiedCholesky k).correctedMatrix

/-- The rowwise Gershgorin safeguard bound `b₁` attached to step `k`. -/
abbrev shiftUpperBound1 (A : ModifiedRun n f) (k : ℕ) : ℝ :=
  (A.modifiedCholesky k).shiftUpperBound1

/-- The diagonal-correction safeguard bound `b₂` attached to step `k`. -/
abbrev shiftUpperBound2 (A : ModifiedRun n f) (k : ℕ) : ℝ :=
  (A.modifiedCholesky k).shiftUpperBound2

/-- The explicit gradient data agrees with the canonical gradient of `f` at every iterate. -/
theorem gradient_eq (A : ModifiedRun n f) (k : ℕ) :
    ∇ f (A.x k) = A.g k :=
  (A.hasGradientAt k).gradient

/-- The explicit Hessian data agrees with the Hessian of `f` at every iterate. -/
theorem hessianAt (A : ModifiedRun n f) (k : ℕ) :
    HasFDerivAt (∇ f)
      ((Matrix.toEuclideanCLM :
          Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ]
            EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
        (A.G k))
      (A.x k) :=
  A.hessian k

/-- Converting the explicit Hessian matrix `G_k` through `Matrix.toEuclideanCLM` recovers the
canonical Hessian operator `fderiv ℝ (∇ f) (A.x k)`. -/
theorem toEuclideanCLM_G (A : ModifiedRun n f) (k : ℕ) :
    (Matrix.toEuclideanCLM :
        Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ]
          EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
      (A.G k) =
      fderiv ℝ (∇ f) (A.x k) := by
  symm
  simpa using (A.hessianAt k).fderiv

/-- The explicit Hessian matrix `G_k` is the Euclidean matrix representative of the canonical
Hessian operator `fderiv ℝ (∇ f) (A.x k)`. -/
theorem G_eq_symm_fderiv_gradient (A : ModifiedRun n f) (k : ℕ) :
    A.G k =
      (Matrix.toEuclideanCLM :
          Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ]
            EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).symm
        (fderiv ℝ (∇ f) (A.x k)) := by
  have h := congrArg
    ((Matrix.toEuclideanCLM :
        Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ]
          EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).symm)
    (A.toEuclideanCLM_G k)
  simpa using h

/-- The corrected linear system can be read directly against the canonical gradient
`∇ f (A.x k)`. -/
theorem linearSystem_eq_neg_gradient (A : ModifiedRun n f) (k : ℕ) :
    (A.correctedMatrix k).mulVec (A.d k).ofLp = -(∇ f (A.x k)).ofLp := by
  simpa [A.gradient_eq k] using A.linearSystem k

/-- The safeguard shift `ν_k` is `0` when the correction vanishes and otherwise equals
`min (b₁, b₂)`. -/
theorem shift_eq_if_correctionMatrix
    (A : ModifiedRun n f) (k : ℕ) :
    A.ν k = if A.correctionMatrix k = 0 then 0 else
      min (A.shiftUpperBound1 k) (A.shiftUpperBound2 k) := by
  by_cases hE : A.correctionMatrix k = 0
  · rw [ite_eq_left hE]
    exact A.shift_eq_zero_of_correction_eq_zero k hE
  · rw [ite_eq_right hE]
    exact A.shift_eq_min_of_correction_ne_zero k hE

/-- At every step, the modified Newton run records the Hessian, the positive-definite corrected
matrix, the corrected linear system, exact line search, and the iterate update. -/
theorem step (A : ModifiedRun n f) (k : ℕ) :
    HasFDerivAt (∇ f)
      ((Matrix.toEuclideanCLM :
          Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ]
            EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
        (A.G k))
      (A.x k) ∧
      (A.correctedMatrix k).PosDef ∧
      (A.correctedMatrix k).mulVec (A.d k).ofLp = -(A.g k).ofLp ∧
      IsExactLineSearchStepOnNonnegativeRay f (A.x k) (A.d k) (A.α k) ∧
      A.x (k + 1) = A.x k + A.α k • A.d k :=
  ⟨A.hessianAt k, A.corrected_posDef k, A.linearSystem k, A.exactLineSearch k, A.update k⟩

/-- The update rule identifies `x (k + 1)` with the line-search step `x k + α k • d k`. -/
theorem nextIterate_eq_add_direction (A : ModifiedRun n f) (k : ℕ) :
    A.x (k + 1) = A.x k + A.α k • A.d k :=
  A.update k

end ModifiedRun

end Newton

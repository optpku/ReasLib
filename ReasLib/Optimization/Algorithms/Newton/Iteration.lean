/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Full-step Newton trajectories

A Euclidean Newton trajectory records iterates, gradients, Hessian
matrices, directions, and a positive stopping tolerance. When the gradient
norm exceeds the tolerance, the Hessian system has the negative gradient
as its right-hand side and the next iterate takes the full Newton step.

The module characterizes termination by the gradient norm and constructs
the tail trajectory starting at any recorded iterate.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming* (2006), Chapter 3.
-/

public section

noncomputable section

open scoped Gradient

namespace Newton

/-- A full-step Newton trajectory for minimizing a real-valued objective `f` on Euclidean space.
It records a positive tolerance `ε`, the initial point `x0`, iterates `x`, directions `s`,
gradients `g`, and Hessian matrices `G`, with `x 0 = x0`. The recorded gradient is the
gradient of `f` at every iterate. At each index `k` with `ε < ‖g k‖`, the matrix `G k`
represents the derivative of the gradient, the direction solves the Newton linear system
in coordinates, and the next iterate is `x (k + 1) = x k + s k`. -/
structure Iteration (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ) where
  ε : ℝ
  x0 : EuclideanSpace ℝ (Fin n)
  x : ℕ → EuclideanSpace ℝ (Fin n)
  s : ℕ → EuclideanSpace ℝ (Fin n)
  g : ℕ → EuclideanSpace ℝ (Fin n)
  G : ℕ → Matrix (Fin n) (Fin n) ℝ
  eps_pos : 0 < ε
  x_zero : x 0 = x0
  hasGradientAt : ∀ k : ℕ, HasGradientAt f (g k) (x k)
  hessian : ∀ k : ℕ, ε < ‖g k‖ →
    HasFDerivAt (∇ f) (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (G k)) (x k)
  linearSystem : ∀ k : ℕ, ε < ‖g k‖ → (G k).mulVec (s k).ofLp = -(g k).ofLp
  update : ∀ k : ℕ, ε < ‖g k‖ → x (k + 1) = x k + s k

variable {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}

/-- The tail of a Newton trajectory starting at the recorded point `A.x k`.
It retains the objective, tolerance, and Newton laws, with each recorded sequence
at index `j` taken from the original trajectory at `k + j`. -/
@[expose]
def Iteration.tailFrom (A : Iteration n f) (k : ℕ) : Iteration n f where
  ε := A.ε
  x0 := A.x k
  x := fun j => A.x (k + j)
  s := fun j => A.s (k + j)
  g := fun j => A.g (k + j)
  G := fun j => A.G (k + j)
  eps_pos := A.eps_pos
  x_zero := rfl
  hasGradientAt := fun j => A.hasGradientAt (k + j)
  hessian := fun j hj => A.hessian (k + j) hj
  linearSystem := fun j hj => A.linearSystem (k + j) hj
  update := by
    intro j hj
    simpa only [Nat.add_succ] using A.update (k + j) hj

namespace Iteration

/-- Construct a Newton trajectory from a positive tolerance and sequences satisfying the
Newton laws, with the zeroth iterate as the initial point. -/
@[expose] def ofSequences (ε : ℝ) (x s g : ℕ → EuclideanSpace ℝ (Fin n))
    (G : ℕ → Matrix (Fin n) (Fin n) ℝ) (hε : 0 < ε)
    (hGrad : ∀ k, HasGradientAt f (g k) (x k))
    (hHessian : ∀ k, ε < ‖g k‖ →
      HasFDerivAt (∇ f) (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (G k)) (x k))
    (hLinearSystem : ∀ k, ε < ‖g k‖ → (G k).mulVec (s k).ofLp = -(g k).ofLp)
    (hUpdate : ∀ k, ε < ‖g k‖ → x (k + 1) = x k + s k) : Newton.Iteration n f where
  ε := ε
  x0 := x 0
  x := x
  s := s
  g := g
  G := G
  eps_pos := hε
  x_zero := rfl
  hasGradientAt := hGrad
  hessian := hHessian
  linearSystem := hLinearSystem
  update := hUpdate

/-- The sequence of iterates recorded by a Newton trajectory. -/
@[expose] def iterates (A : Newton.Iteration n f) : ℕ → EuclideanSpace ℝ (Fin n) :=
  A.x

/-- Evaluating the iterate sequence at `k` gives the recorded point `A.x k`. -/
theorem iterates_apply (A : Newton.Iteration n f) (k : ℕ) : A.iterates k = A.x k :=
  rfl

/-- The recorded gradient agrees with the canonical gradient of `f` at every iterate. -/
theorem gradient_eq (A : Newton.Iteration n f) (k : ℕ) : ∇ f (A.x k) = A.g k :=
  (A.hasGradientAt k).gradient

/-- The Newton stopping condition at index `k` is that the recorded gradient norm is at most
the tolerance. -/
@[expose] def terminatedAt (A : Newton.Iteration n f) (k : ℕ) : Prop :=
  ‖A.g k‖ ≤ A.ε

/-- The stopping predicate is equivalent to the weak gradient-norm bound `‖A.g k‖ ≤ A.ε`. -/
theorem terminatedAt_iff (A : Newton.Iteration n f) (k : ℕ) :
    A.terminatedAt k ↔ ‖A.g k‖ ≤ A.ε :=
  Iff.rfl

/-- When the gradient norm exceeds the tolerance, the recorded matrix represents the Hessian,
the direction solves the Newton linear system in coordinates, and the next iterate adds
that direction to the current point. -/
theorem step (A : Newton.Iteration n f) {k : ℕ} (hNotStopped : A.ε < ‖A.g k‖) :
    HasFDerivAt (∇ f) (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (A.G k)) (A.x k) ∧
      (A.G k).mulVec (A.s k).ofLp = -(A.g k).ofLp ∧
      A.x (k + 1) = A.x k + A.s k :=
  ⟨A.hessian k hNotStopped, A.linearSystem k hNotStopped, A.update k hNotStopped⟩

end Iteration
end Newton

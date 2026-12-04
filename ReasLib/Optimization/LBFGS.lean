/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The L-BFGS two-loop recursion

The limited-memory BFGS recursion applies an inverse Hessian approximation to a
gradient using a list of displacement and gradient-difference pairs. It first
visits the pairs from newest to oldest, then applies the initial linear
approximation and visits the pairs from oldest to newest. The module gives the
one-pair expansion and identifies reciprocal curvature with the inverse of a
dot product in Euclidean coordinates.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 5.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace LBFGS

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The reciprocal curvature scalar `ρ = ⟪s, y⟫_ℝ⁻¹` attached to one L-BFGS correction pair. -/
def rho (s y : E) : ℝ :=
  (⟪s, y⟫_ℝ)⁻¹

/-- A stored L-BFGS correction pair consisting of the displacement `s` and the gradient
difference `y`. Its reciprocal curvature scalar is defined as `ρ = ⟪s, y⟫_ℝ⁻¹`. -/
structure CorrectionPair (E : Type*) where
  s : E
  y : E

/-- The reciprocal curvature scalar attached to a stored L-BFGS correction pair. -/
abbrev CorrectionPair.rho (entry : CorrectionPair E) : ℝ :=
  LBFGS.rho entry.s entry.y

/-- The reverse loop in the L-BFGS two-loop recursion. For a history ordered from the oldest
stored pair to the newest one, this loop visits the entries in reverse order and returns the
final vector `q` together with the coefficients `αᵢ` listed again from oldest to newest. -/
def backwardLoop (q : E) (history : List (CorrectionPair E)) : E × List ℝ :=
  history.reverse.foldl
    (fun (state : E × List ℝ) entry ↦
      let α := entry.rho * ⟪entry.s, state.1⟫_ℝ
      (state.1 - α • entry.y, α :: state.2))
    (q, [])

/-- The forward loop in the L-BFGS two-loop recursion. The history is ordered from the oldest
stored pair to the newest one, and the coefficient list is aligned with that same order. -/
def forwardLoop
    (r : E) (history : List (CorrectionPair E)) (alphas : List ℝ) : E :=
  (List.zip history alphas).foldl
    (fun r pair ↦
      let entry := pair.1
      let α := pair.2
      let β := entry.rho * ⟪entry.y, r⟫_ℝ
      r + (α - β) • entry.s)
    r

/-- The L-BFGS two-loop recursion for computing the action `Hₖ gₖ`. The input `history`
is the memory of stored correction pairs `(sᵢ, yᵢ)` ordered from `(s_{k-m}, y_{k-m})` to
`(s_{k-1}, y_{k-1})`, so its length is the memory parameter `m`. For each stored pair,
the recursion uses the reciprocal curvature scalar `ρᵢ := ⟪sᵢ, yᵢ⟫_ℝ⁻¹`.
Step 1 sets `q := gₖ`. Step 2 runs the reverse loop
`αᵢ := ρᵢ * ⟪sᵢ, q⟫_ℝ`, `q := q - αᵢ • yᵢ`. Step 3 sets `r := Hₖ⁽⁰⁾ q`.
Step 4 runs the forward loop `β := ρᵢ * ⟪yᵢ, r⟫_ℝ`, `r := r + (αᵢ - β) • sᵢ`.
In Euclidean coordinates, a matrix `Hₖ⁽⁰⁾` is supplied as a linear endomorphism using
`Matrix.toEuclideanLin`. -/
def twoLoop
    (Hk0 : E →ₗ[ℝ] E) (gk : E) (history : List (CorrectionPair E)) : E :=
  let backward := backwardLoop gk history
  forwardLoop (Hk0 backward.1) history backward.2

/-- For a single stored pair, the two-loop recursion expands to one backward update, one
application of `Hₖ^(0)`, and one forward correction. -/
theorem twoLoop_singleton
    (Hk0 : E →ₗ[ℝ] E) (gk : E) (entry : CorrectionPair E) :
    twoLoop Hk0 gk [entry] =
      let α := entry.rho * ⟪entry.s, gk⟫_ℝ
      let q := gk - α • entry.y
      let r := Hk0 q
      let β := entry.rho * ⟪entry.y, r⟫_ℝ
      r + (α - β) • entry.s := rfl

end

section

variable {n : ℕ}

/-- On finite-dimensional real Euclidean space, reciprocal curvature is the inverse of the
coordinate dot product. -/
@[simp] theorem rho_eq_dotProduct (s y : EuclideanSpace ℝ (Fin n)) :
    rho s y = (dotProduct s y)⁻¹ := by
  simp [rho, PiLp.inner_apply, dotProduct, mul_comm]

end

end LBFGS

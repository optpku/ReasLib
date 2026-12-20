/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Linear estimators of random vectors

A coefficient matrix defines an estimator by sending each observed
Euclidean vector to its image under the matrix. The evaluation lemma
expresses this transformation pointwise.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 4.
-/

public section

noncomputable section

namespace ProbabilityTheory

universe u v w

variable {Ω : Type u} {n : Type v} {m : Type w} [Fintype m] [DecidableEq m]

/-- The estimator obtained by applying the coefficient matrix `B` to the observed random vector
`Z`. -/
@[expose]
def linearEstimator (B : Matrix n m ℝ) (Z : Ω → EuclideanSpace ℝ m) :
    Ω → EuclideanSpace ℝ n :=
  fun ω ↦ B.toEuclideanLin (Z ω)

/-- At `ω`, the linear estimator is the action of the coefficient matrix `B` on `Z ω`. -/
theorem linearEstimator_apply (B : Matrix n m ℝ) (Z : Ω → EuclideanSpace ℝ m) (ω : Ω) :
    linearEstimator B Z ω = B.toEuclideanLin (Z ω) := rfl

end ProbabilityTheory

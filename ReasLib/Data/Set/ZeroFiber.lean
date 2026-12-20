/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Set.Operations

/-!
# Zero fibers

The solution set of an equation `F x = 0` is the preimage of the singleton
`{0}` under `F`. The membership lemma rewrites membership in this set as the
original equation. The construction only needs a zero in the codomain.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*, Section 4.4.
-/

@[expose] public section

universe u v

namespace SmoothNonlinearEquationProblem

variable {E₁ : Type u} {E₂ : Type v}
variable [Zero E₂]

/-- The exact solution set of `problem` is its zero fiber, the preimage of `{0}`. -/
def solutionSet (problem : E₁ → E₂) : Set E₁ :=
  problem ⁻¹' ({0} : Set E₂)

/-- A point lies in the zero fiber of `problem` exactly when `problem` vanishes there. -/
@[simp]
theorem mem_solutionSet_iff
    (problem : E₁ → E₂) (x : E₁) :
    x ∈ solutionSet problem ↔ problem x = 0 :=
  Iff.rfl

end SmoothNonlinearEquationProblem

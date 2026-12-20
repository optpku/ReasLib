/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs

/-!
# A linear estimating certificate

On a feasible set, the estimating function sums the affine models of an
objective at the first iterates, with a common term added to each model.
The weights in the sum start at index one. The accuracy certificate divides
the infimum of this function on the feasible set by the sum of those weights.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace ReasLib.Optimization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The shifted sum of the first `t` weights `a (k + 1)` for `k < t`. -/
def shiftedWeightSum (a : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ k ∈ Finset.range t, a (k + 1)

/-- On the feasible set `Q`, sum the affine models at the first `t` iterates, with `ψ` added
to each model before weighting by `a (k + 1)`. -/
def linearEstimatingFunction
    (Q : Set E) (a : ℕ → ℝ) (f : E → ℝ) (gradF : E → E) (ψ : Q → ℝ) (xSeq : ℕ → Q)
    (t : ℕ) : Q → ℝ :=
  fun x ↦
    ∑ k ∈ Finset.range t,
      a (k + 1) *
        (f (xSeq k) + inner ℝ (gradF (xSeq k)) ((x : E) - (xSeq k : E)) + ψ x)

/-- The linear estimating accuracy certificate is the real infimum of the estimating function
on `Q`, divided by the shifted weight sum. -/
def linearEstimatingAccuracyCertificate
    (Q : Set E) (a : ℕ → ℝ) (f : E → ℝ) (gradF : E → E) (ψ : Q → ℝ) (xSeq : ℕ → Q)
    (t : ℕ) : ℝ :=
  sInf (Set.range (linearEstimatingFunction Q a f gradF ψ xSeq t)) / shiftedWeightSum a t

end ReasLib.Optimization

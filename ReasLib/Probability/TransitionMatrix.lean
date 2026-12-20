/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Stochastic and translation-invariant transition matrices

A matrix with extended nonnegative real entries is stochastic when each row sums
to one, which makes every entry finite. On an additive commutative group,
translation invariance means that the entry from `x` to `y` depends only on `y - x`.
The entry for a given displacement is therefore read from the origin row.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 17.
-/

public section

open scoped ENNReal

namespace ProbabilityTheory

universe u

variable {E : Type u}

/-- An extended nonnegative real matrix on `E` is stochastic if every row has total mass one.
Its entries are nonnegative by their type. -/
@[expose] def IsStochasticMatrix (p : E → E → ℝ≥0∞) : Prop :=
  ∀ x : E, ∑' y : E, p x y = 1

/-- Every entry of a stochastic matrix is finite, since each row has total mass one. -/
theorem IsStochasticMatrix.entry_ne_top {p : E → E → ℝ≥0∞}
    (hp : IsStochasticMatrix p) (i j : E) : p i j ≠ ∞ := by
  have hrow : (∑' x, p i x) ≠ ∞ := by rw [hp i]; exact ENNReal.one_ne_top
  exact (ENNReal.lt_top_of_tsum_ne_top hrow j).ne

variable [AddCommGroup E]

/-- A step matrix on an additive commutative group is translation invariant if each entry
`p x y` equals the entry from the origin to the displacement `y - x`. -/
@[expose] def IsTranslationInvariantStepMatrix (p : E → E → ℝ≥0∞) : Prop :=
  ∀ x y : E, p x y = p 0 (y - x)

/-- In a translation-invariant step matrix, the entry for a displacement `z` from `x`
equals the entry for the same displacement from the origin. -/
theorem IsTranslationInvariantStepMatrix.apply_add
    {p : E → E → ℝ≥0∞} (h : IsTranslationInvariantStepMatrix p) (x z : E) :
    p x (x + z) = p 0 z := by
  have hstep : p x (x + z) = p 0 ((x + z) - x) := h x (x + z)
  simpa using hstep

end ProbabilityTheory

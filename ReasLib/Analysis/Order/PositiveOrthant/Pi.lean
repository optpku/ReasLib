/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Set.Defs

/-!
# Positive orthant of a real product

`PoissonLikelihood.positiveOrthant ι` is the product of the open positive
rays indexed by `ι`. Membership is equivalent to strict positivity of
every coordinate. The definition works for arbitrary index types and
provides the positive-rate domain used for Poisson likelihoods.
-/

public section

namespace PoissonLikelihood

universe u

/-- The positive orthant in the real coordinate space `ι → ℝ` over an arbitrary index type. -/
@[expose]
def positiveOrthant (ι : Type u) : Set (ι → ℝ) :=
  Set.pi Set.univ (fun _ ↦ Set.Ioi (0 : ℝ))

/-- Membership in `positiveOrthant ι` means that every coordinate is strictly positive. -/
theorem mem_positiveOrthant_iff {ι : Type u} (lambda : ι → ℝ) :
    lambda ∈ positiveOrthant ι ↔ ∀ i, 0 < lambda i := by
  simp [positiveOrthant]

end PoissonLikelihood

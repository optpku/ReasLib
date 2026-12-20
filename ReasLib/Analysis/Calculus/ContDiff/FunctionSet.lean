/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Sets of continuously differentiable functions

`Set.contDiffOneOn Ω` collects the real-valued functions on a real normed space
that are continuously differentiable within `Ω`. The membership lemma rewrites
membership as the corresponding `ContDiffOn` condition.
-/

public section

namespace Set

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The set of real-valued functions on the ambient normed space `E` that are
continuously differentiable on `Ω`, in the sense of `ContDiffOn ℝ 1`. -/
@[expose] def contDiffOneOn (Ω : Set E) : Set (E → ℝ) := {f | ContDiffOn ℝ 1 f Ω}

/-- A real-valued function belongs to `contDiffOneOn Ω` exactly when it satisfies
`ContDiffOn ℝ 1` on `Ω`. -/
@[simp] theorem mem_contDiffOneOn_iff {Ω : Set E} {f : E → ℝ} :
    f ∈ contDiffOneOn Ω ↔ ContDiffOn ℝ 1 f Ω :=
  Iff.rfl

end Set

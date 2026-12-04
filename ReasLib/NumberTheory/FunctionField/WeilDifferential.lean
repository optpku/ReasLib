/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.NumberTheory.FunctionField.Adeles

/-!
# Adelic prerequisites for Weil differentials

This module re-exports the adelic setup for a one-variable function field.
It includes places given by discrete valuation rings containing the constants,
the adele ring formed as a restricted product of the local completions, and
the lattices of adeles whose local valuations are bounded by a divisor.
-/

@[expose] public section

open scoped RatFunc

noncomputable section

universe u

variable (k K : Type u) [Field k] [Field K] [Algebra k K]
variable [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K]

namespace FunctionField

end FunctionField

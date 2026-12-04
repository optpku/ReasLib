/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Algebra.Field.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPowerSeries.Basic

/-!
# Imports for split nodes in formal power series rings

This module reexports the basic API for multivariate formal power series,
including the indeterminates and coefficients. It also gathers the field,
ideal quotient and algebra equivalence APIs used to describe split node
quotients over a field.
-/

@[expose] public section

noncomputable section

universe u

namespace MvPowerSeries

variable {k : Type u} [Field k]

end MvPowerSeries

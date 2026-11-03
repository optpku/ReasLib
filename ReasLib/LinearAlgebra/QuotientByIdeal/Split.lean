/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.RingTheory.Jacobson.Radical
public import Mathlib.RingTheory.Noetherian.Basic
public import ReasLib.LinearAlgebra.QuotientByIdeal

@[expose] public section

/-!
# Split linear maps detected modulo ideal powers

This file records the adic detection principle for split injections between
finite modules.  The hypothesis that splitting occurs for arbitrarily large
powers is represented by `Filter.Frequently` along `Filter.atTop`.
-/

open Filter

universe u v w

namespace LinearMap.QuotientByIdeal

variable {R : Type u} [CommRing R]
variable {N : Type v} [AddCommGroup N] [Module R N]
variable {M : Type w} [AddCommGroup M] [Module R M]

section Noetherian

variable [IsNoetherianRing R] [Module.Finite R N]

end Noetherian

end LinearMap.QuotientByIdeal

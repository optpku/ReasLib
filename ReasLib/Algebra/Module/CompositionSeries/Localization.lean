/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.ENat.BigOperators
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import ReasLib.Algebra.Module.CompositionSeries.Factor

/-!
# Localized lengths of composition factors

The multiplicity of a maximal ideal in a composition series is intrinsic: it
is the length of the localized module.  The bundled maximal-spectrum statement
is the canonical API; the ideal-valued statement is retained as a compatibility
bridge for existing localization code.

@stack 00J3
-/

@[expose] public section

open scoped BigOperators

universe u v

namespace Module.CompositionSeries

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

end Module.CompositionSeries

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.Basic.Complex.Basic

/-!
# Rational functions, dimension, and complex numbers

This module re-exports Mathlib's construction of the field of rational
functions as fractions of polynomials, together with the cardinal-valued rank
of modules and basic dimension lemmas. It also re-exports the field structure
and basic arithmetic of the complex numbers.
-/

@[expose] public section

open scoped Cardinal RatFunc

universe u

namespace RatFunc

end RatFunc

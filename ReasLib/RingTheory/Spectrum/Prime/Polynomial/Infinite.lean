/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Basic.Finite.Defs
public import Mathlib.RingTheory.Spectrum.Prime.Defs

/-!
# Polynomial spectra and infinitude

This module reexports field definitions, the basic algebra of univariate
polynomials, and the notions of finite and infinite types. It also reexports
the prime spectrum as the type of prime ideals ordered by inclusion.
-/

@[expose] public section

universe u

open Polynomial

namespace PrimeSpectrum

end PrimeSpectrum

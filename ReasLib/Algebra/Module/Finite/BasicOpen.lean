/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Localization.Finiteness
public import ReasLib.AlgebraicGeometry.PrimeSpectrum.Notation

/-!
# Module finiteness on basic open sets

This module re-exports finiteness results for localizations and the notation for basic open
sets in the prime spectrum. The basic open `D(f)` consists of primes that do not contain `f`
and corresponds to the spectrum of the ring obtained by inverting `f`.
-/

@[expose] public section

universe u v w

open PrimeSpectrum
open scoped PrimeSpectrum


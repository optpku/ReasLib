/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.LocalProperties.FinitePresentation
public import ReasLib.AlgebraicGeometry.PrimeSpectrum.Notation

/-!
# Finite presentation on basic open covers

This module re-exports the local criterion for finite presentation. If elements of a
commutative ring generate the unit ideal and the module is finitely presented after
localization at each of those elements, then the module is finitely presented over the
ring. It also provides the prime spectrum notation `D(f)` for basic opens and `V(T)`
for zero loci.
-/

@[expose] public section

universe u v w

open PrimeSpectrum
open scoped PrimeSpectrum


/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.PuncturedSpectrum
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Pullback
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Intrinsic
public import ReasLib.RingTheory.Depth
public import ReasLib.RingTheory.Depth.RegularQuotient
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.Algebra.Regular.Defs

/-!
# Picard groups and depth on punctured spectra

This module brings together punctured spectra and pullback on Picard groups,
which sends a line bundle to its pullback along a scheme morphism. The algebraic
imports provide dualizing complexes, module depth, regular elements and regular
local rings, and Krull dimension and localization at primes.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory
open scoped ENat

universe u

namespace AlgebraicGeometry.PuncturedSpectrum

end AlgebraicGeometry.PuncturedSpectrum

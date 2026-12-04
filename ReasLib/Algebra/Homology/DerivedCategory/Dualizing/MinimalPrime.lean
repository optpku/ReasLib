/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Localization
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Normalized.ZeroDimensional
public import ReasLib.RingTheory.KrullDimension.Prime

/-!
# Imports for dualizing complexes at minimal primes

This module groups localization at prime ideals with the dualizing-complex
APIs for localization and zero-dimensional rings. It also exports the Krull
dimension API for prime quotients.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.IsDualizingComplex

end CategoryTheory.DerivedCategory.IsDualizingComplex

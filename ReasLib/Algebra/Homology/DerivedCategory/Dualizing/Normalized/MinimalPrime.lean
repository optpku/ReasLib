/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Normalized.Ext
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Normalized.ZeroDimensional
public import ReasLib.RingTheory.Ideal.MinimalPrime.Localization
public import ReasLib.RingTheory.KrullDimension.Prime

/-!
# Imports for normalized dualizing complexes at minimal primes

This module gathers the Ext and zero-dimensional APIs for normalized
dualizing complexes. It also exports module localization at prime ideals,
ring localization at minimal primes, and the Krull dimension of prime
quotients.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.IsNormalizedDualizingComplex

end CategoryTheory.DerivedCategory.IsNormalizedDualizingComplex

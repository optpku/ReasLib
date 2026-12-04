/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Order.WithBotTop
public import ReasLib.Algebra.Category.ModuleCat.SupportedOn.NonminimalPrimes
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing
public import ReasLib.Algebra.Module.IdealPower.Predicate
public import ReasLib.RingTheory.Depth.Localization
public import ReasLib.RingTheory.Ideal.Localization
public import ReasLib.RingTheory.Spectrum.Prime.AssociatedSubset

/-!
# Support and depth for local cohomology

This module re-exports constructions for nonminimal primes and pairs of closed
supports, along with the comparison of a finite module's depth over a local
ring with its depth after localization at a prime. It also exposes derived
duality and ideal-power torsion infrastructure used in studying local cohomology.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace Ideal.LocalCohomology

end Ideal.LocalCohomology

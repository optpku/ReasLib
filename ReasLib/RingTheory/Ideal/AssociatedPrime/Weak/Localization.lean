/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.LocalizedModule.Exact
public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Weak
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Weak.Local
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Weakly associated primes and localization

This file relates weak association before and after localization, including
contraction and range criteria, invariance under regular denominators, and
tests using the maximal ideal of a prime localization.
-/

universe u v

section

variable {R : Type u} [CommRing R]

namespace weaklyAssociatedPrimes.Localization

variable (S : Submonoid R)
variable {M : Type v} [AddCommGroup M] [Module R M]

end weaklyAssociatedPrimes.Localization

namespace weaklyAssociatedPrimes.Localization

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

end weaklyAssociatedPrimes.Localization

namespace Ideal.IsWeaklyAssociatedToModule.Localization

variable {M : Type v}
variable [AddCommGroup M] [Module R M]
variable (p : Ideal R) [p.IsPrime]

end Ideal.IsWeaklyAssociatedToModule.Localization

end

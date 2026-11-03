/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.KrullDimension.FiniteType.DimensionFormula

@[expose] public section

/-!
# Height-one primes in a finite fraction-field extension

@stack 02MA

The fraction-field algebra action is selected by
`FractionRing.algebraOfInjective`.  It remains scoped inside the finiteness
hypothesis because this action depends on the chosen injective map and should
not be installed globally.
-/

noncomputable section

universe u v

namespace Ideal

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B]
variable [IsDomain A] [IsDomain B] [Algebra A B]

end Ideal

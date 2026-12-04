/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Valuation.PrimeChain
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalizationQuotient
public import ReasLib.AlgebraicGeometry.Scheme.Cover.V.Criteria
public import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-!
# Localization and quotient in valuative coverings

This module reexports the morphism from the coproduct of `Spec (A_p)` and `Spec (A / p)`
to `Spec A`, induced by localization at a prime `p` and quotient by `p`. It brings this
construction together with valuation-ring theory, affine morphisms, and the lifting
properties used to study singleton `V` coverings.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

namespace LocalizationQuotientCoprod

variable (A : Type u) [CommRing A] [IsDomain A] [ValuationRing A]
variable (p : Ideal A) [p.IsPrime]

end LocalizationQuotientCoprod

end AlgebraicGeometry

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.SpecialFiber.IntersectionPairing

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom.SpecialFiber

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable [Field K] [Algebra R K] [IsFractionRing R K]
variable (C : SchemeOverField K) [Curve C] [Smooth C.hom] 

variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
variable [Flat f] [Scheme.Hom.FiniteType f] [IsProper f] [Scheme.Regular X]

variable (n : ℕ)
variable (components : Fin n ≃ irreducibleComponents (f.fiber (IsLocalRing.closedPoint R)))
variable (a b : Fin n → ℤ)

/- Lemma 55.9.6 (1): the component-degree pairing is bilinear over `ℤ` in the
coefficient vector and the Picard class. -/

/- Lemma 55.9.6 (2): pairing with the component divisor class is symmetric in the
coefficient vectors. -/

end AlgebraicGeometry.Scheme.Hom.SpecialFiber

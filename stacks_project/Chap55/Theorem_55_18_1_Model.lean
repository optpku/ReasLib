/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Curve.SemistableReduction.Model

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Hom
open scoped AlgebraicGeometry

universe u

#check (AlgebraicGeometry.Scheme.Hom.RationalCurve :
  ∀ (k : Type u) [Field k] (X : SchemeOverField k), Type (u))

#check (AlgebraicGeometry.Scheme.Hom.RationalCurve.ofIso :
  ∀ {k : Type u} [Field k] {X : SchemeOverField k}
    (iso : X ≅ ProjectiveSpace.schemeOver k 1),
    RationalCurve k X)

#check (AlgebraicGeometry.Scheme.Hom.specialFiber :
  ∀ {R : Type u} [CommRing R] [IsLocalRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)),
    Scheme.{u})


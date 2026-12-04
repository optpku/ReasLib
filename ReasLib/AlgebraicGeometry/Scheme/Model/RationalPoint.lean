/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Smooth.Basic
public import ReasLib.AlgebraicGeometry.Scheme.OverField.BaseField
public import ReasLib.AlgebraicGeometry.Scheme.SpecialFiber
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve.ArithmeticGenus
public import ReasLib.AlgebraicGeometry.Scheme.Model.Regular

/-!
# Rational-point setup for regular models of curves

This file sets up the hypotheses for studying a smooth curve with a rational
point and a proper, flat, regular model of finite type over a discrete valuation
ring. The data include an identification of the curve with the generic fiber,
a bijective map on global sections for the curve's structure morphism, and a
finite indexing of the irreducible components of the closed fiber.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

section

variable (R K : Type u) [h_commRing : CommRing R] [h_domain : IsDomain R]
variable [h_dvr : IsDiscreteValuationRing R]
variable [h_field : Field K] [h_algebra : Algebra R K]
variable [h_fractionRing : IsFractionRing R K]
variable (π : R) (hπ : Irreducible π)
variable (C : SchemeOverField K) [h_curve : Curve C] [h_smooth : Smooth C.hom]

variable (h_globalSections : Function.Bijective (Scheme.Hom.globalSectionsMap C.hom))
variable (h_C_point : SchemeOverField.BaseField.hasRationalPoint C)
variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
variable [h_flat : Flat f] [h_finiteType : Scheme.Hom.FiniteType f]
variable [h_proper : IsProper f] [h_regular : Scheme.Regular X]
variable (genericFiberIso : C ≅ Over.mk
  (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R K)))))
variable (n : ℕ)
variable (components : Fin n ≃ irreducibleComponents (f.fiber (IsLocalRing.closedPoint R)))

end

end AlgebraicGeometry.Scheme.Hom

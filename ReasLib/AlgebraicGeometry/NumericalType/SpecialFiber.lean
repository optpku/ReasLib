/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.NumericalType.Genus
public import ReasLib.Algebra.Category.CommAlgCat.Module
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.SpecialFiber
public import ReasLib.AlgebraicGeometry.Scheme.SpecialFiber.GenusFormula
public import ReasLib.AlgebraicGeometry.Scheme.SpecialFiber.IntersectionProperties
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Numerical data of special fibers

This module brings together the genus of a numerical type and the
scheme-theoretic data of a special fiber, including its reduced irreducible
components, their multiplicities and their intersection pairing. It also
re-exports tools for global sections and the arithmetic genus of curves.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Hom
open scoped AlgebraicGeometry BigOperators

noncomputable section

universe u

namespace NumericalType

variable (R K : Type u)
variable [hCommRing : CommRing R] [hDomain : IsDomain R]
  [hDVR : IsDiscreteValuationRing R]
variable [hField : Field K] [hAlgebra : Algebra R K] [hFractionRing : IsFractionRing R K]
variable (π : R) (hπ : Irreducible π)
variable (C : SchemeOverField K) [hCurve : Curve C] [hSmooth : Smooth C.hom]
   [hProperC : IsProper C.hom]

variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
variable [hFlat : Flat f] [hFiniteType : Scheme.Hom.FiniteType f]
  [hProper : IsProper f] [hRegular : Scheme.Regular X]

variable (n : ℕ)
variable (components : Fin n ≃ irreducibleComponents (f.fiber (IsLocalRing.closedPoint R)))

section Construction

variable (h_component_proper :
  ∀ i, IsProper (SpecialFiber.componentToResidueField f (components i)))
variable (h_component_dimension :
  ∀ i, topologicalKrullDim (SpecialFiber.component f (components i)) ≤ 1)

end Construction

end NumericalType

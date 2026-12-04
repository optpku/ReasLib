/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.NumericalType.SpecialFiber
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections.Field
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections.Proper
public import ReasLib.AlgebraicGeometry.Scheme.OverField.BaseField
public import ReasLib.AlgebraicGeometry.Scheme.SpecialFiber.GenusBound
public import ReasLib.AlgebraicGeometry.Scheme.SpecialFiber.Intersection
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Basic

/-!
# Special-fibre genus and global sections

This module brings together imports for genus and intersection calculations in
the special fibre of a scheme over a discrete valuation ring. It re-exports the
reduced irreducible components of the fibre, results on global sections of
schemes over fields, and material on projective morphisms and curves.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.SpecialFiber

section

variable (R K : Type u) [hCommRing : CommRing R] [hDomain : IsDomain R]
  [hDVR : IsDiscreteValuationRing R]
variable [hField : Field K] [hAlgebra : Algebra R K] [hFractionRing : IsFractionRing R K]
variable (π : R) (hπ : Irreducible π)
variable (C : SchemeOverField K) [hCurve : Curve C] [hSmooth : Smooth C.hom]

variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
variable [hFlat : Flat f] [hFiniteType : Scheme.Hom.FiniteType f]
  [hProper : IsProper f] [hRegular : Scheme.Regular X]

variable (n : ℕ)
variable (components : Fin n ≃ irreducibleComponents (f.fiber (IsLocalRing.closedPoint R)))
variable (s : Spec ((Spec (CommRingCat.of R)).residueField (IsLocalRing.closedPoint R)) ⟶
  f.fiber (IsLocalRing.closedPoint R))
variable (h_section : s ≫ f.fiberToSpecResidueField (IsLocalRing.closedPoint R) = 𝟙 _)
variable (h_smooth : (f.fiberToSpecResidueField (IsLocalRing.closedPoint R)).SmoothAt
  (s (by
    let closedPoint (Y : Scheme.{u}) (y : Y) : Spec (Y.residueField y) :=
      IsLocalRing.closedPoint (Y.residueField y)
    exact closedPoint (Spec (CommRingCat.of R)) (IsLocalRing.closedPoint R))))

end

end AlgebraicGeometry.Scheme.Hom.SpecialFiber

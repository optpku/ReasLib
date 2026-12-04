/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Over
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.ExceptionalCurve
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Proper
public import ReasLib.AlgebraicGeometry.Scheme.SpecialFiber.Intersection
public import ReasLib.AlgebraicGeometry.Scheme.SpecialFiber.Genus

/-!
# Intersecting components of a special fibre

This module re-exports the intersection and genus APIs for special-fibre
components over a discrete valuation ring, together with the exceptional-curve
and relative projective-space APIs. The local setup considers a flat proper
regular model of a smooth curve and two distinct irreducible components of its
closed fibre with nonempty intersection.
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
variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
variable [h_flat : Flat f] [h_finiteType : FiniteType f] [h_proper : IsProper f]
variable [h_regular : Scheme.Regular X]
variable (genericFiberIso : C ≅ Over.mk
  (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R K)))))
variable (n : ℕ)
variable (components : Fin n ≃ irreducibleComponents (f.fiber (IsLocalRing.closedPoint R)))
variable (i j : Fin n) (hij : i ≠ j)

variable (h_intersects : Set.Nonempty
  ((components i : Set (f.fiber (IsLocalRing.closedPoint R))) ∩
    (components j : Set (f.fiber (IsLocalRing.closedPoint R)))))

end

end AlgebraicGeometry.Scheme.Hom

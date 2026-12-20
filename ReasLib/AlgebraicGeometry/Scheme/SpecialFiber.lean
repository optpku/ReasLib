/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.IrreducibleComponent
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Approximation
public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Spec
public import ReasLib.AlgebraicGeometry.Scheme.IrreducibleComponent.Multiplicity
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType
public import ReasLib.AlgebraicGeometry.Scheme.Regular

/-!
# Special fibres as effective Cartier divisors

This file names the ideal sheaf, reduced components, and multiplicities of the closed fibre of
a scheme over a local ring.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- The ideal-sheaf datum of the fibre over the closed point of a local base. -/
noncomputable def specialFiberIdeal
    {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R)) : X.IdealSheafData :=
  (f.fiberι (IsLocalRing.closedPoint R)).ker

/-- The immersion of the fibre over the closed point of a local ring is closed. -/
instance instIsClosedImmersionSpecialFiber
    {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R)) :
    IsClosedImmersion (f.fiberι (IsLocalRing.closedPoint R)) := by
  letI : IsClosedImmersion
      ((Spec (CommRingCat.of R)).fromSpecResidueField (IsLocalRing.closedPoint R)) :=
    isClosed_singleton_iff_isClosedImmersion.mp (IsLocalRing.isClosed_singleton_closedPoint R)
  change IsClosedImmersion (Limits.pullback.fst f
    ((Spec (CommRingCat.of R)).fromSpecResidueField (IsLocalRing.closedPoint R)))
  infer_instance

/-- The subscheme cut out by the special-fibre ideal is canonically isomorphic to the fibre. -/
noncomputable def specialFiberIso
    {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R)) :
    f.specialFiberIdeal.subscheme ≅ f.fiber (IsLocalRing.closedPoint R) :=
  (asIso (f.fiberι (IsLocalRing.closedPoint R)).toImage).symm

/-- The special-fibre isomorphism commutes with the immersions into the total space. -/
theorem specialFiberIso_hom_fiberι
    {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R)) :
    f.specialFiberIso.hom ≫ f.fiberι (IsLocalRing.closedPoint R) =
      f.specialFiberIdeal.subschemeι := by
  change inv (f.fiberι (IsLocalRing.closedPoint R)).toImage ≫
      f.fiberι (IsLocalRing.closedPoint R) = _
  exact (IsIso.inv_comp_eq _).2 (f.fiberι (IsLocalRing.closedPoint R)).toImage_imageι.symm

/-- A reduced irreducible component of the special fibre, regarded as an ideal-sheaf datum on
the total space. -/
noncomputable def specialFiberComponent
    {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R))
    (i : irreducibleComponents (f.fiber (IsLocalRing.closedPoint R))) :
    X.IdealSheafData :=
  (IdealSheafData.vanishingIdeal
    ((f.fiber (IsLocalRing.closedPoint R)).irreducibleComponentClosed i)).map
      (f.fiberι (IsLocalRing.closedPoint R))

end AlgebraicGeometry.Scheme.Hom

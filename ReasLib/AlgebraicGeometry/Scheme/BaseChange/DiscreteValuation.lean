/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.RingTheory.RingHom.Flat
public import ReasLib.AlgebraicGeometry.Scheme.BaseChange.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.ResidueField
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.Specialization
public import ReasLib.RingTheory.DiscreteValuationRing.Extension.Basic

/-!
# Generic and special fibres under discrete valuation ring extensions

Affine base change along an extension of discrete valuation rings preserves
both the generic and closed points. Their residue-field maps give flat spectrum
morphisms, and point preservation identifies the corresponding fibres.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.AffineBaseChange

/-- The residue-field spectrum map of `Spec R' ⟶ Spec R` at the generic point
of `Spec R'` is flat. -/
instance instFlat_specMap_residueFieldMap_genericPoint (R R' : Type u)
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R']
    [Algebra R R'] [IsExtensionOfDiscreteValuationRings R R'] :
    Flat (Spec.map ((specMap R R').residueFieldMap
      (genericPoint (Spec (CommRingCat.of R'))))) :=
  (Flat.SpecMap_iff
      (f := (specMap R R').residueFieldMap
        (genericPoint (Spec (CommRingCat.of R'))))).2
    (RingHom.Flat.of_isField (Field.toIsField _)
      ((specMap R R').residueFieldMap
        (genericPoint (Spec (CommRingCat.of R')))).hom)

/-- The residue-field spectrum map of `Spec R' ⟶ Spec R` at the closed point
of `Spec R'` is flat. -/
instance instFlat_specMap_residueFieldMap_closedPoint (R R' : Type u)
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R']
    [Algebra R R'] [IsExtensionOfDiscreteValuationRings R R'] :
    Flat (Spec.map ((specMap R R').residueFieldMap (IsLocalRing.closedPoint R'))) :=
  (Flat.SpecMap_iff
      (f := (specMap R R').residueFieldMap (IsLocalRing.closedPoint R'))).2
    (RingHom.Flat.of_isField (Field.toIsField _)
      ((specMap R R').residueFieldMap (IsLocalRing.closedPoint R')).hom)

end AlgebraicGeometry.Scheme.AffineBaseChange

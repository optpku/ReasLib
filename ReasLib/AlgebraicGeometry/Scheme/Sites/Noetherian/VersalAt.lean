/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.VersalAt
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Noetherian.TangentSpace
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints.LocallyNoetherian

/-!
# Versality of sections of Type-valued functors

A section of a Type-valued functor on locally Noetherian schemes over a
locally Noetherian base is versal at a finite type point when restriction
along pointed maps `Spec(A) ⟶ V` has the Schlessinger lifting property.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite CategoryTheory.ObjectProperty
open AlgebraicGeometry.GroupoidsOver (residueFieldType fromResidueField)
open AlgebraicGeometry.GroupoidsOver.Predeformation
open AlgebraicGeometry.AlgebraicSpace (ofOver homOnLocallyNoetherian)

noncomputable section

universe u v

namespace AlgebraicGeometry.Scheme.Over

/-- The structure morphism `Spec(κ(v0)) ⟶ S`. -/
abbrev residueToS {S : Scheme.{u}} (V : Over S) (v0 : V.left) :
    Spec (CommRingCat.of (residueFieldType v0)) ⟶ S :=
  fromResidueField v0 ≫ V.hom

/-- The residue-field point `Spec(κ(v0)) ⟶ V` as a morphism of `Over S`. -/
def fromResidueOver {S : Scheme.{u}} (V : Over S) (v0 : V.left) :
    Over.mk (residueToS V v0) ⟶ V :=
  Over.homMk (fromResidueField v0) rfl

/-- Restriction of a section of a Type-valued functor along a morphism of
locally Noetherian schemes over `S`. -/
def restrictAlong {S : Scheme.{u}} [IsLocallyNoetherian S]
    (F : (locallyNoetherian S).FullSubcategoryᵒᵖ ⥤ Type v)
    {V : Over S} [IsLocallyNoetherian V.left]
    (ξ : F.obj (op (asLocallyNoetherian V))) {W : Over S}
    [IsLocallyNoetherian W.left] (f : W ⟶ V) :
    F.obj (op (asLocallyNoetherian W)) :=
  F.map (op (asLocallyNoetherianMap f)) ξ

namespace IsVersalAt

end IsVersalAt

end AlgebraicGeometry.Scheme.Over

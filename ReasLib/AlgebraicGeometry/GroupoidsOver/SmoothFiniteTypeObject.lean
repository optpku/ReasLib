/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType
public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Basic.Core
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Smooth
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Basic
public import ReasLib.CategoryTheory.Bicategory.InducedBicategory.Iso
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.PresheafEquivalence.OfPresheaf
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.TwoCell
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.Equivalence
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat
public import ReasLib.AlgebraicGeometry.GroupoidsOver.VersalAt

/-!
# Smooth finite-type 2-Yoneda objects

A finite-type scheme `U ⟶ S` together with an object of a category fibred in
groupoids over `U` whose 2-Yoneda 1-morphism is smooth, approximating a given
residue object at a finite-type point.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

/-- Restriction morphism `Spec(κ(u0)) ⟶ U` in `Over S`. -/
def fromResidueFieldOverHom {S U : Scheme.{u}} (hU : U ⟶ S) (u0 : U) :
    Over.mk (fromResidueField u0 ≫ hU) ⟶ Over.mk hU :=
  Over.homMk (fromResidueField u0) rfl

/-- Restriction of an object `x` of `X` over `U ⟶ S` along `Spec(κ(u0)) ⟶ U`. -/
def restrictToResidueField {S : Scheme.{u}} {X : GroupoidsOver S} {U : Scheme.{u}}
    (hU : U ⟶ S) (x : X.total) (hx : X.p.obj x = Over.mk hU) (u0 : U) :
    X.total :=
  IsPreFibered.pullbackObj hx (fromResidueFieldOverHom hU u0)

/-- Transport of `Spec(k) ⟶ S` along a residue-field identification
`κ(u0) ≃+* k`, as a morphism in `Over S`. -/
def residueIsoOverHom {S : Scheme.{u}} {k : Type u} [Field k]
    (kToS : Spec (CommRingCat.of k) ⟶ S) {U : Scheme.{u}} (toS : U ⟶ S)
    (u0 : U) (residueIso : residueFieldType u0 ≃+* k)
    (residueIso_over :
      fromResidueField u0 ≫ toS =
        Spec.map (CommRingCat.ofHom residueIso.symm.toRingHom) ≫ kToS) :
    Over.mk (fromResidueField u0 ≫ toS) ⟶ Over.mk kToS :=
  Over.homMk (Spec.map (CommRingCat.ofHom residueIso.symm.toRingHom))
    residueIso_over.symm

namespace SmoothFiniteTypeObject

variable {S : Scheme.{u}} {X : GroupoidsOver S}
variable {k : Type u} [Field k] {kToS : Spec (CommRingCat.of k) ⟶ S}
variable {x0 : X.p.Fiber (Over.mk kToS)}

end SmoothFiniteTypeObject

end AlgebraicGeometry.GroupoidsOver

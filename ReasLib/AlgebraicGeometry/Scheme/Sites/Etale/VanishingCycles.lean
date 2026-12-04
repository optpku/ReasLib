/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Henselization
public import ReasLib.AlgebraicGeometry.Scheme.Henselization.Map
public import ReasLib.AlgebraicGeometry.Scheme.GeometricPoint.Map
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Abelian
public import ReasLib.CategoryTheory.Sites.Derived.Sections
public import ReasLib.CategoryTheory.Sites.Derived.SectionsComparison
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Cochain.ExactFirst
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Additive

/-!
# Small étale sheaf constructions for vanishing cycles

This module sets up abelian sheaves on the small étale site and their unbounded
derived category. Global sections are evaluation at the identity étale object,
and `unitToPullback` compares that object with the base change of the target's
identity object along a scheme morphism.

The predicate `InducedStrictHenselizationTriangle` expresses that a map between
chosen strict henselizations at a geometric point and its image commutes with
the structural maps over the original scheme morphism.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Functor.RightDerived
open AlgebraicGeometry

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.EtaleVanishingCycles

-- Construct sheafification using the inf-semilattice of covering sieves.
attribute [local instance 2000] isCofiltered_of_semilatticeInf_nonempty

/-- Abelian coefficients in a universe containing the small étale site. -/
abbrev Coefficients (X : Scheme.{u}) :=
  Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}

/-- The actual unbounded derived category of abelian étale sheaves. -/
abbrev Complexes (X : Scheme.{u}) := DerivedCategory (Coefficients X)

/-- The identity object of the small étale site. -/
abbrev unitObject (X : Scheme.{u}) : X.Etale :=
  MorphismProperty.Over.mk _ (𝟙 X) inferInstance

/-- The canonical inverse image, left adjoint to étale direct image. -/
abbrev inverseImage {X Y : Scheme.{u}} (f : X ⟶ Y) :
    Coefficients Y ⥤ Coefficients X :=
  Etale.Abelian.inverseImage f

/-- Global sections, evaluated at the identity étale object. -/
abbrev sections (X : Scheme.{u}) : Coefficients X ⥤ AddCommGrpCat.{u + 1} :=
  siteAbelianSectionsFunctor X.smallEtaleTopology (unitObject X)

/-- The canonical map from the identity étale object to its base-changed presentation. -/
def unitToPullback {X Y : Scheme.{u}} (f : X ⟶ Y) :
    unitObject X ⟶ (smallEtalePullback f).obj (unitObject Y) :=
  MorphismProperty.Over.homMk
    (pullback.lift (f := 𝟙 Y) (g := f) f (𝟙 X)
      ((Category.comp_id f).trans (Category.id_comp f).symm))
    (pullback.lift_snd _ _ _)

/-- A morphism between chosen strict henselization schemes is compatible with the structural maps to the base. -/
abbrev InducedStrictHenselizationTriangle {X S : Scheme.{u}} {RshS RshX : Type u}
    (f : X ⟶ S) (xbar : GeometricPoint X)
    [CommRing RshS]
    [Algebra (S.presheaf.stalk (xbar.map f).image) RshS]
    [IsStrictHenselizationOf
      (S.presheaf.stalk (xbar.map f).image) RshS]
    [CommRing RshX] [Algebra (X.presheaf.stalk xbar.image) RshX]
    [IsStrictHenselizationOf (X.presheaf.stalk xbar.image) RshX]
    (h : strictHenselizationScheme X xbar RshX ⟶
      strictHenselizationScheme S (xbar.map f) RshS) : Prop :=
  h ≫ strictHenselizationMap S (xbar.map f) RshS =
    strictHenselizationMap X xbar RshX ≫ f

end AlgebraicGeometry.Scheme.EtaleVanishingCycles

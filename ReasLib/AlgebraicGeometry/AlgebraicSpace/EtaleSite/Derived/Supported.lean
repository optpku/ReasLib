/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms
public import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Basic
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Derived
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism
public import Mathlib.CategoryTheory.CommSq
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Closed.InverseImage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Comparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleLocal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Atlas.Input
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FieldPoints
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.PresentationRestriction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.GeometricPoint
public import ReasLib.CategoryTheory.Functor.Derived.Model

/-!
# Étale derived categories of algebraic spaces with support on a closed subspace

Abelian sheaves and derived categories on the small étale site of an algebraic space,
together with the strictly full subcategory `D_|Z|(X_étale)` of objects whose
cohomology sheaves are supported on the closed image of a closed immersion.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- Abelian sheaves on the small étale site of an algebraic space. -/
abbrev EtaleSheaf {S : Scheme.{u}} (X : AlgebraicSpace S) :=
  Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1}

-- Local instance justification (defeq pin): sheaf preadditive inference otherwise differs from the Abelian-induced structures fixed by DerivedCategory.Qh and exact-derived factorization; pin the existing canonical projections consistently for homotopy categories, additive binders, and derived models.
attribute [local instance 2000] Abelian.toPreadditive Preadditive.preadditiveHasZeroMorphisms

/-- The homotopy category of cochain complexes of abelian étale sheaves on an algebraic space. -/
abbrev EtaleHomotopy {S : Scheme.{u}} (X : AlgebraicSpace S) [Abelian (EtaleSheaf X)]
    [HasSheafify (smallEtaleTopology X) AddCommGrpCat.{u + 1}] :=
  HomotopyCategory (EtaleSheaf X) (ComplexShape.up ℤ)

/-- The derived category `D(X_étale)` of abelian étale sheaves on an algebraic space. -/
abbrev EtaleDerived {S : Scheme.{u}} (X : AlgebraicSpace S) [Abelian (EtaleSheaf X)]
    [HasSheafify (smallEtaleTopology X) AddCommGrpCat.{u + 1}]
    [HasDerivedCategory (EtaleSheaf X)] :=
  DerivedCategory (EtaleSheaf X)

/-- Quasi-isomorphisms in the homotopy category of abelian étale sheaves on an algebraic space. -/
abbrev etaleQuasiIso {S : Scheme.{u}} (X : AlgebraicSpace S) [Abelian (EtaleSheaf X)]
    [HasSheafify (smallEtaleTopology X) AddCommGrpCat.{u + 1}] :=
  HomotopyCategory.quasiIso (EtaleSheaf X) (ComplexShape.up ℤ)

/-- The localization from the étale homotopy category to the étale derived category. -/
abbrev etaleDerivedQuotient {S : Scheme.{u}} (X : AlgebraicSpace S) [Abelian (EtaleSheaf X)]
    [HasSheafify (smallEtaleTopology X) AddCommGrpCat.{u + 1}]
    [HasDerivedCategory (EtaleSheaf X)] :
    EtaleHomotopy X ⥤ EtaleDerived X :=
  (DerivedCategory.Qh : EtaleHomotopy X ⥤ EtaleDerived X)

variable {S : Scheme.{u}}

/-- An explicit total right-derived model of an additive functor between categories of
abelian étale sheaves on algebraic spaces. -/
abbrev EtaleRightDerivedModel {X Y : AlgebraicSpace S}
    [Abelian (EtaleSheaf X)] [Abelian (EtaleSheaf Y)]
    [HasSheafify (smallEtaleTopology X) AddCommGrpCat.{u + 1}]
    [HasSheafify (smallEtaleTopology Y) AddCommGrpCat.{u + 1}]
    [HasDerivedCategory (EtaleSheaf X)] [HasDerivedCategory (EtaleSheaf Y)]
    (F : EtaleSheaf X ⥤ EtaleSheaf Y) [F.Additive] :=
  CategoryTheory.Functor.RightDerived.Model
    (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ etaleDerivedQuotient Y)
    (etaleDerivedQuotient X) (etaleQuasiIso X)

variable {S : Scheme.{u}} {X Z : AlgebraicSpace S} (i : Z ⟶ X) [IsClosedImmersion i]

variable [Abelian (EtaleSheaf X)]

variable [HasSheafify (smallEtaleTopology X) AddCommGrpCat.{u + 1}]
variable [HasDerivedCategory (EtaleSheaf X)]

end AlgebraicGeometry.AlgebraicSpace

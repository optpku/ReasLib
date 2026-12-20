/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.InverseSystem
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.DirectImage.BaseChange
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Cochain
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Homology
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Derived
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived

/-!
# Higher direct images of complexes of abelian étale sheaves

The degree-`p` higher direct image of a cochain complex is the degree-`p`
cohomology sheaf of its total right derived pushforward. A map of complexes
induces a map of these sheaves through the derived category.

For a commutative square of schemes, the inverse-image composition
isomorphisms and the pullback–pushforward adjunctions give the ordinary
base-change map from the pullback of a direct image to the direct image
of the pullback.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Functor
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open CategoryTheory.Sheaf
open ComplexShape

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

/-- The total derived pushforward of cochain complexes of abelian étale sheaves. -/
abbrev etaleAbelianPushforwardDerived {T U : Scheme.{u}} (f : U ⟶ T)
    [HasSheafify U.smallEtaleTopology AddCommGrpCat.{u}]
    [HasSheafify T.smallEtaleTopology AddCommGrpCat.{u}]
    [HasDerivedCategory (Sheaf U.smallEtaleTopology AddCommGrpCat.{u})]
    [HasDerivedCategory (Sheaf T.smallEtaleTopology AddCommGrpCat.{u})]
    [((smallEtalePullback f).sheafPushforwardContinuous AddCommGrpCat.{u}
        T.smallEtaleTopology U.smallEtaleTopology).Additive]
    [Functor.HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived
        ((smallEtalePullback f).sheafPushforwardContinuous AddCommGrpCat.{u}
          T.smallEtaleTopology U.smallEtaleTopology))
      (HomologicalComplex.quasiIso
        (Sheaf U.smallEtaleTopology AddCommGrpCat.{u}) (ComplexShape.up ℤ))] :
    DerivedCategory (Sheaf U.smallEtaleTopology AddCommGrpCat.{u}) ⥤
      DerivedCategory (Sheaf T.smallEtaleTopology AddCommGrpCat.{u}) :=
  RightDerived.Cochain.functor
    ((smallEtalePullback f).sheafPushforwardContinuous AddCommGrpCat.{u}
      T.smallEtaleTopology U.smallEtaleTopology)

namespace HigherDirectImage

namespace Complex

section Values

variable {T U : Scheme.{u}} (f : U ⟶ T)
variable [HasSheafify U.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasSheafify T.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasDerivedCategory (Sheaf U.smallEtaleTopology AddCommGrpCat.{u})]
variable [HasDerivedCategory (Sheaf T.smallEtaleTopology AddCommGrpCat.{u})]
variable [((smallEtalePullback f).sheafPushforwardContinuous AddCommGrpCat.{u}
    T.smallEtaleTopology U.smallEtaleTopology).Additive]
variable [Functor.HasRightDerivedFunctor
    (RightDerived.Cochain.toDerived
      ((smallEtalePullback f).sheafPushforwardContinuous AddCommGrpCat.{u}
        T.smallEtaleTopology U.smallEtaleTopology))
    (HomologicalComplex.quasiIso
      (Sheaf U.smallEtaleTopology AddCommGrpCat.{u}) (ComplexShape.up ℤ))]

/-- The degree-`p` higher direct image of a cochain complex is homology of its total derived pushforward. -/
def value (K : CochainComplex (Sheaf U.smallEtaleTopology AddCommGrpCat.{u}) ℤ) (p : ℤ) :
    Sheaf T.smallEtaleTopology AddCommGrpCat.{u} :=
  (DerivedCategory.homologyFunctor
      (Sheaf T.smallEtaleTopology AddCommGrpCat.{u}) p).obj
    ((etaleAbelianPushforwardDerived f).obj (DerivedCategory.Q.obj K))

/-- A morphism of cochain complexes induces a morphism between their derived higher direct images. -/
def map {K L : CochainComplex (Sheaf U.smallEtaleTopology AddCommGrpCat.{u}) ℤ}
    (φ : K ⟶ L) (p : ℤ) : value f K p ⟶ value f L p :=
  (DerivedCategory.homologyFunctor
      (Sheaf T.smallEtaleTopology AddCommGrpCat.{u}) p).map
    ((etaleAbelianPushforwardDerived f).map (DerivedCategory.Q.map φ))

end Values

section Squares

variable {S X S' X' : Scheme.{u}}
variable (vertical : X ⟶ S) (vertical' : X' ⟶ S')
variable (top : X' ⟶ X) (bottom : S' ⟶ S)
variable (comm : top ≫ vertical = vertical' ≫ bottom)
variable [HasSheafify S.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasSheafify S'.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasSheafify X'.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasWeakSheafify S.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasWeakSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasWeakSheafify S'.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasWeakSheafify X'.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasDerivedCategory (Sheaf S.smallEtaleTopology AddCommGrpCat.{u})]
variable [HasDerivedCategory (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
variable [HasDerivedCategory (Sheaf S'.smallEtaleTopology AddCommGrpCat.{u})]
variable [HasDerivedCategory (Sheaf X'.smallEtaleTopology AddCommGrpCat.{u})]
variable [∀ {T U : Scheme.{u}} (morphism : U ⟶ T)
    (presheaf : T.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}),
    (smallEtalePullback morphism).op.HasLeftKanExtension presheaf]
variable [∀ {T U : Scheme.{u}} (morphism : U ⟶ T),
    ((smallEtalePullback morphism).sheafPushforwardContinuous AddCommGrpCat.{u}
      T.smallEtaleTopology U.smallEtaleTopology).IsRightAdjoint]
variable [((smallEtalePullback vertical).sheafPushforwardContinuous AddCommGrpCat.{u}
    S.smallEtaleTopology X.smallEtaleTopology).Additive]
variable [((smallEtalePullback vertical').sheafPushforwardContinuous AddCommGrpCat.{u}
    S'.smallEtaleTopology X'.smallEtaleTopology).Additive]
variable [Functor.HasRightDerivedFunctor
    (RightDerived.Cochain.toDerived
      ((smallEtalePullback vertical).sheafPushforwardContinuous AddCommGrpCat.{u}
        S.smallEtaleTopology X.smallEtaleTopology))
    (HomologicalComplex.quasiIso
      (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (up ℤ))]
variable [Functor.HasRightDerivedFunctor
    (RightDerived.Cochain.toDerived
      ((smallEtalePullback vertical').sheafPushforwardContinuous AddCommGrpCat.{u}
        S'.smallEtaleTopology X'.smallEtaleTopology))
    (HomologicalComplex.quasiIso
      (Sheaf X'.smallEtaleTopology AddCommGrpCat.{u}) (up ℤ))]

/-- The adjunction mate of a commutative scheme square compares inverse image of pushforward with pushforward of inverse image. -/
def ordinaryBaseChange :
    (smallEtalePullback vertical).sheafPushforwardContinuous AddCommGrpCat.{u}
        S.smallEtaleTopology X.smallEtaleTopology ⋙
      (smallEtalePullback bottom).sheafPullback AddCommGrpCat.{u}
        S.smallEtaleTopology S'.smallEtaleTopology ⟶
    (smallEtalePullback top).sheafPullback AddCommGrpCat.{u}
        X.smallEtaleTopology X'.smallEtaleTopology ⋙
      (smallEtalePullback vertical').sheafPushforwardContinuous AddCommGrpCat.{u}
        S'.smallEtaleTopology X'.smallEtaleTopology :=
  let inverseSquare := (inverseImageCompIso vertical' bottom) ≪≫
    eqToIso (congrArg
      (fun morphism => (smallEtalePullback morphism).sheafPullback AddCommGrpCat.{u}
        S.smallEtaleTopology X'.smallEtaleTopology) comm.symm) ≪≫
    (inverseImageCompIso top vertical).symm
  ((mateEquiv
    (G := (smallEtalePullback bottom).sheafPullback AddCommGrpCat.{u}
      S.smallEtaleTopology S'.smallEtaleTopology)
    (H := (smallEtalePullback top).sheafPullback AddCommGrpCat.{u}
      X.smallEtaleTopology X'.smallEtaleTopology)
    ((smallEtalePullback vertical).sheafAdjunctionContinuous AddCommGrpCat.{u}
      S.smallEtaleTopology X.smallEtaleTopology)
    ((smallEtalePullback vertical').sheafAdjunctionContinuous AddCommGrpCat.{u}
      S'.smallEtaleTopology X'.smallEtaleTopology)) inverseSquare.hom)

end Squares

end Complex

end HigherDirectImage

end AlgebraicGeometry.Scheme.Etale

end

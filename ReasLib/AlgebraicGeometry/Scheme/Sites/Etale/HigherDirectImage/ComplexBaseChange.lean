/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.HigherDirectImage.Complex
public import Mathlib.CategoryTheory.Adjunction.CompositionIso
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso

/-!
# Base change setup for higher direct images of étale complexes

The higher direct image in degree p is the degree-p homology of the total
derived pushforward of a cochain complex of abelian étale sheaves. The module
identifies pullback of the small étale site and inverse image of abelian sheaves
along an identity morphism with their respective identity functors. It also
records the assumptions for a commutative square and for two composable squares.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open CategoryTheory.Functor
open ComplexShape

noncomputable section
universe u

namespace AlgebraicGeometry.Scheme.Etale.HigherDirectImage.Complex

set_option backward.isDefEq.respectTransparency.types false in
/-- Canonical identity comparison for the small étale pullback functor. -/
def siteIdentityIso (S : Scheme.{u}) : smallEtalePullback (𝟙 S) ≅ 𝟭 S.Etale :=
  conjugateIsoEquiv
    (MorphismProperty.Over.mapPullbackAdj (T := Scheme.{u}) @AlgebraicGeometry.Etale ⊤
      (𝟙 S) (inferInstance : AlgebraicGeometry.Etale (𝟙 S)) trivial)
    (Adjunction.id (C := S.Etale))
    (MorphismProperty.Over.mapId (T := Scheme.{u}) (P := @AlgebraicGeometry.Etale) ⊤ S).symm

section Values

variable {T U : Scheme.{u}} (f : U ⟶ T)
variable [HasSheafify U.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasSheafify T.smallEtaleTopology AddCommGrpCat.{u}]
variable [IsGrothendieckAbelian.{u + 1, u + 1, u + 1}
    (Sheaf U.smallEtaleTopology AddCommGrpCat.{u})]
variable [IsGrothendieckAbelian.{u + 1, u + 1, u + 1}
    (Sheaf T.smallEtaleTopology AddCommGrpCat.{u})]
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

/-- The higher direct image of a complex is homology of its total derived pushforward. -/
theorem value_obj
    (K : CochainComplex (Sheaf U.smallEtaleTopology AddCommGrpCat.{u}) ℤ) (p : ℤ) :
    value f K p =
      (DerivedCategory.homologyFunctor (Sheaf T.smallEtaleTopology AddCommGrpCat.{u}) p).obj
        ((etaleAbelianPushforwardDerived f).obj (DerivedCategory.Q.obj K)) := rfl

end Values

variable [∀ {S X : Scheme.{u}} (f : X ⟶ S),
  ((smallEtalePullback f).sheafPushforwardContinuous AddCommGrpCat.{u}
    S.smallEtaleTopology X.smallEtaleTopology).IsRightAdjoint]

/-- Identity inverse image of abelian étale sheaves is identified through the chosen adjunction. -/
def inverseImageIdIso (S : Scheme.{u}) :
    (smallEtalePullback (𝟙 S)).sheafPullback AddCommGrpCat.{u}
      S.smallEtaleTopology S.smallEtaleTopology ≅ 𝟭 _ :=
  Adjunction.leftAdjointIdIso
    ((smallEtalePullback (𝟙 S)).sheafAdjunctionContinuous AddCommGrpCat.{u}
      S.smallEtaleTopology S.smallEtaleTopology)
    (Functor.sheafPushforwardContinuousId' (siteIdentityIso S) AddCommGrpCat.{u}
      S.smallEtaleTopology)

section IdentityLaw

variable {S X : Scheme.{u}} (f : X ⟶ S)
variable [HasSheafify S.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasWeakSheafify S.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasWeakSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
variable [IsGrothendieckAbelian.{u + 1, u + 1, u + 1}
  (Sheaf S.smallEtaleTopology AddCommGrpCat.{u})]
variable [IsGrothendieckAbelian.{u + 1, u + 1, u + 1}
  (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
variable [∀ {T U : Scheme.{u}} (m : U ⟶ T)
    (G : T.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}), (smallEtalePullback m).op.HasLeftKanExtension G]
variable [((smallEtalePullback f).sheafPushforwardContinuous AddCommGrpCat.{u}
  S.smallEtaleTopology X.smallEtaleTopology).Additive]
variable [Functor.HasRightDerivedFunctor
  (Functor.RightDerived.Cochain.toDerived
    ((smallEtalePullback f).sheafPushforwardContinuous AddCommGrpCat.{u}
      S.smallEtaleTopology X.smallEtaleTopology))
  (HomologicalComplex.quasiIso (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (ComplexShape.up ℤ))]

end IdentityLaw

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
variable [IsGrothendieckAbelian.{u + 1, u + 1, u + 1}
    (Sheaf S.smallEtaleTopology AddCommGrpCat.{u})]
variable [IsGrothendieckAbelian.{u + 1, u + 1, u + 1}
    (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
variable [IsGrothendieckAbelian.{u + 1, u + 1, u + 1}
    (Sheaf S'.smallEtaleTopology AddCommGrpCat.{u})]
variable [IsGrothendieckAbelian.{u + 1, u + 1, u + 1}
    (Sheaf X'.smallEtaleTopology AddCommGrpCat.{u})]
variable [HasDerivedCategory (Sheaf S.smallEtaleTopology AddCommGrpCat.{u})]
variable [HasDerivedCategory (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
variable [HasDerivedCategory (Sheaf S'.smallEtaleTopology AddCommGrpCat.{u})]
variable [HasDerivedCategory (Sheaf X'.smallEtaleTopology AddCommGrpCat.{u})]
variable [∀ {T U : Scheme.{u}} (morphism : U ⟶ T)
    (presheaf : T.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}),
    (smallEtalePullback morphism).op.HasLeftKanExtension presheaf]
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

end Squares

section Squares
variable {S₀ X₀ S₁ X₁ S₂ X₂ : Scheme.{u}}
variable (f₀ : X₀ ⟶ S₀) (f₁ : X₁ ⟶ S₁) (f₂ : X₂ ⟶ S₂)
variable (a : X₁ ⟶ X₀) (b : X₂ ⟶ X₁) (s : S₁ ⟶ S₀) (t : S₂ ⟶ S₁)
variable (h₁ : a ≫ f₀ = f₁ ≫ s) (h₂ : b ≫ f₁ = f₂ ≫ t)

variable [HasSheafify S₀.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasWeakSheafify S₀.smallEtaleTopology AddCommGrpCat.{u}]
variable [IsGrothendieckAbelian.{u + 1, u + 1, u + 1}
  (Sheaf S₀.smallEtaleTopology AddCommGrpCat.{u})]
variable [HasSheafify X₀.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasWeakSheafify X₀.smallEtaleTopology AddCommGrpCat.{u}]
variable [IsGrothendieckAbelian.{u + 1, u + 1, u + 1}
  (Sheaf X₀.smallEtaleTopology AddCommGrpCat.{u})]
variable [HasSheafify S₁.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasWeakSheafify S₁.smallEtaleTopology AddCommGrpCat.{u}]
variable [IsGrothendieckAbelian.{u + 1, u + 1, u + 1}
  (Sheaf S₁.smallEtaleTopology AddCommGrpCat.{u})]
variable [HasSheafify X₁.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasWeakSheafify X₁.smallEtaleTopology AddCommGrpCat.{u}]
variable [IsGrothendieckAbelian.{u + 1, u + 1, u + 1}
  (Sheaf X₁.smallEtaleTopology AddCommGrpCat.{u})]
variable [HasSheafify S₂.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasWeakSheafify S₂.smallEtaleTopology AddCommGrpCat.{u}]
variable [IsGrothendieckAbelian.{u + 1, u + 1, u + 1}
  (Sheaf S₂.smallEtaleTopology AddCommGrpCat.{u})]
variable [HasSheafify X₂.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasWeakSheafify X₂.smallEtaleTopology AddCommGrpCat.{u}]
variable [IsGrothendieckAbelian.{u + 1, u + 1, u + 1}
  (Sheaf X₂.smallEtaleTopology AddCommGrpCat.{u})]
variable [∀ {T U : Scheme.{u}} (m : U ⟶ T)
    (G : T.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}), (smallEtalePullback m).op.HasLeftKanExtension G]
variable [((smallEtalePullback f₀).sheafPushforwardContinuous AddCommGrpCat.{u}
  S₀.smallEtaleTopology X₀.smallEtaleTopology).Additive]
variable [Functor.HasRightDerivedFunctor
  (Functor.RightDerived.Cochain.toDerived
    ((smallEtalePullback f₀).sheafPushforwardContinuous AddCommGrpCat.{u}
      S₀.smallEtaleTopology X₀.smallEtaleTopology))
  (HomologicalComplex.quasiIso (Sheaf X₀.smallEtaleTopology AddCommGrpCat.{u})
    (ComplexShape.up ℤ))]
variable [((smallEtalePullback f₁).sheafPushforwardContinuous AddCommGrpCat.{u}
  S₁.smallEtaleTopology X₁.smallEtaleTopology).Additive]
variable [Functor.HasRightDerivedFunctor
  (Functor.RightDerived.Cochain.toDerived
    ((smallEtalePullback f₁).sheafPushforwardContinuous AddCommGrpCat.{u}
      S₁.smallEtaleTopology X₁.smallEtaleTopology))
  (HomologicalComplex.quasiIso (Sheaf X₁.smallEtaleTopology AddCommGrpCat.{u})
    (ComplexShape.up ℤ))]
variable [((smallEtalePullback f₂).sheafPushforwardContinuous AddCommGrpCat.{u}
  S₂.smallEtaleTopology X₂.smallEtaleTopology).Additive]
variable [Functor.HasRightDerivedFunctor
  (Functor.RightDerived.Cochain.toDerived
    ((smallEtalePullback f₂).sheafPushforwardContinuous AddCommGrpCat.{u}
      S₂.smallEtaleTopology X₂.smallEtaleTopology))
  (HomologicalComplex.quasiIso (Sheaf X₂.smallEtaleTopology AddCommGrpCat.{u})
    (ComplexShape.up ℤ))]

end Squares

end AlgebraicGeometry.Scheme.Etale.HigherDirectImage.Complex

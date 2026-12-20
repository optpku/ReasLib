/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Module.Pushforward
public import ReasLib.AlgebraicGeometry.Scheme.Compactification.FixedInterior
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived.ExtensionByZero
public import ReasLib.CategoryTheory.Functor.Derived.Composition.Right
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Homotopy.Naturality
public import Mathlib.CategoryTheory.Functor.Derived.Adjunction
public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction

/-!
# Étale direct image along a compactification

For a factorization of a separated morphism of finite type as an open
immersion followed by a proper map, this module gives the adjunction
between composition with the open immersion and pullback on small
étale sites. It identifies the ordinary direct image with the composite
of the two ordinary direct images and names the right-derived direct
image along the open immersion.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open RightDerived.Cochain
open AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {Λ : Type u} [CommRing Λ]

variable {Y : Scheme.{u}} (X : Over Y)
  [IsSeparated X.hom] [Scheme.Hom.FiniteType X.hom]
  [CompactSpace Y] [QuasiSeparatedSpace Y]
  [CompactSpace X.left] [QuasiSeparatedSpace X.left]
  (P : Compactification.Of Y X)
variable [HasSheafify (smallEtaleTopology X.left) (ModuleCat.{u} Λ)]
  [∀ U : X.left.Etale,
  HasWeakSheafify ((smallEtaleTopology X.left).over U) (ModuleCat.{u} Λ)]
  [HasDerivedCategory (Sheaf (smallEtaleTopology X.left) (ModuleCat.{u} Λ))]
  [HasSheafify (smallEtaleTopology (Over.left P.obj.right)) (ModuleCat.{u} Λ)]
  [∀ U : (Over.left P.obj.right).Etale,
  HasWeakSheafify ((smallEtaleTopology (Over.left P.obj.right)).over U)
    (ModuleCat.{u} Λ)]
variable [HasDerivedCategory
  (Sheaf (smallEtaleTopology (Over.left P.obj.right)) (ModuleCat.{u} Λ))]
  [HasSheafify (smallEtaleTopology Y) (ModuleCat.{u} Λ)]
  [∀ U : Y.Etale,
  HasWeakSheafify ((smallEtaleTopology Y).over U) (ModuleCat.{u} Λ)]
  [HasDerivedCategory (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ))]
  [∀ F : X.left.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
  (etaleRestriction (Compactification.Of.ι P)).op.HasLeftKanExtension F]
variable 

  [(etaleModulePushforward (Over.hom P.obj.right) Λ).Additive]
  [HasRightDerivedFunctor
  (RightDerived.Cochain.toDerived
    ((smallEtalePullback (Over.hom P.obj.right)).sheafPushforwardContinuous
      (ModuleCat.{u} Λ) (smallEtaleTopology Y)
      (smallEtaleTopology (Over.left P.obj.right))))
  (HomologicalComplex.quasiIso
    (Sheaf (smallEtaleTopology (Over.left P.obj.right)) (ModuleCat.{u} Λ))
    (ComplexShape.up ℤ))]
variable [(etaleModulePushforward X.hom Λ).Additive]
  [HasRightDerivedFunctor
  (RightDerived.Cochain.toDerived
    ((smallEtalePullback X.hom).sheafPushforwardContinuous
      (ModuleCat.{u} Λ) (smallEtaleTopology Y) (smallEtaleTopology X.left)))
  (HomologicalComplex.quasiIso
    (Sheaf (smallEtaleTopology X.left) (ModuleCat.{u} Λ))
    (ComplexShape.up ℤ))]

variable [(etaleModulePushforward (Compactification.Of.ι P) Λ).Additive]
  [PreservesFiniteLimits
  (((smallEtalePullback (Compactification.Of.ι P)).sheafPushforwardContinuous (ModuleCat.{u} Λ) (smallEtaleTopology (Over.left P.obj.right)) (smallEtaleTopology X.left)))]
  [(etaleModulePushforward
    (Compactification.Of.ι P ≫ Over.hom P.obj.right) Λ).Additive]
variable [(((smallEtalePullback (Compactification.Of.ι P)).sheafPushforwardContinuous (ModuleCat.{u} Λ) (smallEtaleTopology (Over.left P.obj.right)) (smallEtaleTopology X.left)) ⋙
    ((smallEtalePullback (Over.hom P.obj.right)).sheafPushforwardContinuous (ModuleCat.{u} Λ) (smallEtaleTopology Y) (smallEtaleTopology (Over.left P.obj.right)))).Additive]
  [HasRightDerivedFunctor
  (RightDerived.Cochain.toDerived
    (((smallEtalePullback (Compactification.Of.ι P)).sheafPushforwardContinuous (ModuleCat.{u} Λ) (smallEtaleTopology (Over.left P.obj.right)) (smallEtaleTopology X.left)) ⋙
      ((smallEtalePullback (Over.hom P.obj.right)).sheafPushforwardContinuous (ModuleCat.{u} Λ) (smallEtaleTopology Y) (smallEtaleTopology (Over.left P.obj.right)))))
  (HomologicalComplex.quasiIso
    (Sheaf (smallEtaleTopology X.left) (ModuleCat.{u} Λ))
    (ComplexShape.up ℤ))]
set_option backward.isDefEq.respectTransparency.types false in
/-- Site-level adjunction `etaleRestriction ⊣ smallEtalePullback` along the
compactification interior. -/
def etaleInteriorSiteAdjunction :
    etaleRestriction (Compactification.Of.ι P) ⊣
      smallEtalePullback (Compactification.Of.ι P) :=
  MorphismProperty.Over.mapPullbackAdj (T := Scheme.{u}) @AlgebraicGeometry.Etale ⊤
    (Compactification.Of.ι P) (inferInstance : AlgebraicGeometry.Etale (Compactification.Of.ι P))
    trivial

variable [HasRightDerivedFunctor
  (RightDerived.Cochain.toDerived
    (((smallEtalePullback (Compactification.Of.ι P)).sheafPushforwardContinuous (ModuleCat.{u} Λ) (smallEtaleTopology (Over.left P.obj.right)) (smallEtaleTopology X.left))))
  (HomologicalComplex.quasiIso
    (Sheaf (smallEtaleTopology X.left) (ModuleCat.{u} Λ)) (ComplexShape.up ℤ))]

/-- Derived interior pushforward `Rj_*` along the compactification immersion. -/
abbrev etaleDerivedInteriorPushforward :
    DerivedCategory (Sheaf (smallEtaleTopology X.left) (ModuleCat.{u} Λ)) ⥤ DerivedCategory (Sheaf (smallEtaleTopology (Over.left P.obj.right)) (ModuleCat.{u} Λ)) :=
  etaleDerivedPushforward (Compactification.Of.ι P) (Λ := Λ)

variable [(etaleModulePushforward (Over.hom P.obj.right) Λ).IsRightAdjoint]
  [(etaleModuleInverseImage (Over.hom P.obj.right) (Λ := Λ)).Additive]
  [PreservesFiniteLimits (etaleModuleInverseImage (Over.hom P.obj.right) (Λ := Λ))]
  [PreservesFiniteColimits (etaleModuleInverseImage (Over.hom P.obj.right) (Λ := Λ))]

/-- Underived Leray identification `f_* ≅ f̄_* ∘ j_*` along the
compactification triangle. -/
def etaleModulePushforwardLerayIso :
    ((smallEtalePullback X.hom).sheafPushforwardContinuous (ModuleCat.{u} Λ) (smallEtaleTopology Y) (smallEtaleTopology X.left)) ≅
      ((smallEtalePullback (Compactification.Of.ι P)).sheafPushforwardContinuous (ModuleCat.{u} Λ) (smallEtaleTopology (Over.left P.obj.right)) (smallEtaleTopology X.left)) ⋙
        ((smallEtalePullback (Over.hom P.obj.right)).sheafPushforwardContinuous (ModuleCat.{u} Λ) (smallEtaleTopology Y) (smallEtaleTopology (Over.left P.obj.right))) :=
  etaleModulePushforwardCongr (Over.w P.obj.hom).symm ≪≫
    (etaleModulePushforwardCompIso (Compactification.Of.ι P)
      (Over.hom P.obj.right)).symm

end AlgebraicGeometry.Scheme.Etale

end

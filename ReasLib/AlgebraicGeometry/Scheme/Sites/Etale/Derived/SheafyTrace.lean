/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived.UpperShriek
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived.LowerShriek.InternalHom

/-!
# Hypotheses for the étale sheaf trace

For a separated finite-type morphism with a chosen compactification, the
trace is the counit of the adjunction between derived pushforward with
compact support and exceptional inverse image. This file sets up that
adjunction and its use with internal Homs by recording direct-image
hypotheses for the compactifying factorization and tensor hypotheses on the
derived categories of the source, ambient scheme, and target.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open RightDerived.Cochain
open AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

section Conditional

variable {Y : Scheme.{u}} (X : Over Y) {Λ : Type u} [CommRing Λ]
variable [IsSeparated X.hom] [Scheme.Hom.FiniteType X.hom]
variable [CompactSpace Y] [QuasiSeparatedSpace Y]
variable [CompactSpace X.left] [QuasiSeparatedSpace X.left]
variable (P : Compactification.Of Y X)
variable [HasSheafify (smallEtaleTopology X.left) (ModuleCat.{u} Λ)]
variable [∀ U : X.left.Etale,
  HasWeakSheafify ((smallEtaleTopology X.left).over U) (ModuleCat.{u} Λ)]
variable [HasDerivedCategory (Sheaf (smallEtaleTopology X.left) (ModuleCat.{u} Λ))]
variable [HasSheafify (smallEtaleTopology (Over.left P.obj.right)) (ModuleCat.{u} Λ)]
variable [∀ U : (Over.left P.obj.right).Etale,
  HasWeakSheafify ((smallEtaleTopology (Over.left P.obj.right)).over U)
    (ModuleCat.{u} Λ)]
variable [HasDerivedCategory
  (Sheaf (smallEtaleTopology (Over.left P.obj.right)) (ModuleCat.{u} Λ))]
variable [HasSheafify (smallEtaleTopology Y) (ModuleCat.{u} Λ)]
variable [∀ U : Y.Etale,
  HasWeakSheafify ((smallEtaleTopology Y).over U) (ModuleCat.{u} Λ)]
variable [HasDerivedCategory (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ))]
variable [∀ F : X.left.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
  (etaleRestriction (Compactification.Of.ι P)).op.HasLeftKanExtension F]

variable [((smallEtalePullback (Over.hom P.obj.right)).sheafPushforwardContinuous
    (ModuleCat.{u} Λ) (smallEtaleTopology Y)
    (smallEtaleTopology (Over.left P.obj.right))).Additive]
variable [HasRightDerivedFunctor
  (RightDerived.Cochain.toDerived
    ((smallEtalePullback (Over.hom P.obj.right)).sheafPushforwardContinuous
      (ModuleCat.{u} Λ) (smallEtaleTopology Y)
      (smallEtaleTopology (Over.left P.obj.right))))
  (HomologicalComplex.quasiIso
    (Sheaf (smallEtaleTopology (Over.left P.obj.right)) (ModuleCat.{u} Λ))
    (ComplexShape.up ℤ))]
variable [((smallEtalePullback X.hom).sheafPushforwardContinuous
    (ModuleCat.{u} Λ) (smallEtaleTopology Y) (smallEtaleTopology X.left)).Additive]
variable [HasRightDerivedFunctor
  (RightDerived.Cochain.toDerived
    ((smallEtalePullback X.hom).sheafPushforwardContinuous
      (ModuleCat.{u} Λ) (smallEtaleTopology Y) (smallEtaleTopology X.left)))
  (HomologicalComplex.quasiIso
    (Sheaf (smallEtaleTopology X.left) (ModuleCat.{u} Λ))
    (ComplexShape.up ℤ))]

variable [(etaleModulePushforward (Compactification.Of.ι P) Λ).Additive]
variable [PreservesFiniteLimits
  (etaleModulePushforward (Compactification.Of.ι P) Λ)]
variable [PreservesFiniteColimits
  (etaleModulePushforward (Compactification.Of.ι P) Λ)]
variable [(etaleModulePushforward (Compactification.Of.ι P) Λ).PreservesInjectiveObjects]
variable [(ExactFunctor.of
    (etaleModulePushforward (Compactification.Of.ι P) Λ)).obj.PreservesInjectiveObjects]
variable [(etaleModulePushforward (Over.hom P.obj.right) Λ).Additive]
variable [(etaleModulePushforward X.hom Λ).Additive]
variable [(etaleModulePushforward
    (Compactification.Of.ι P ≫ Over.hom P.obj.right) Λ).Additive]
variable [(etaleModulePushforward (Compactification.Of.ι P) Λ ⋙
    etaleModulePushforward (Over.hom P.obj.right) Λ).Additive]
variable [HasRightDerivedFunctor
  (RightDerived.Cochain.toDerived
    (etaleModulePushforward (Compactification.Of.ι P) Λ ⋙
      etaleModulePushforward (Over.hom P.obj.right) Λ))
  (HomologicalComplex.quasiIso
    (Sheaf (smallEtaleTopology X.left) (ModuleCat.{u} Λ))
    (ComplexShape.up ℤ))]
variable [MonoidalCategory (DerivedCategory (Sheaf (smallEtaleTopology X.left) (ModuleCat.{u} Λ)))]
variable [MonoidalClosed (DerivedCategory (Sheaf (smallEtaleTopology X.left) (ModuleCat.{u} Λ)))]
variable [MonoidalCategory (DerivedCategory (Sheaf (smallEtaleTopology (Over.left P.obj.right)) (ModuleCat.{u} Λ)))]
variable [MonoidalClosed (DerivedCategory (Sheaf (smallEtaleTopology (Over.left P.obj.right)) (ModuleCat.{u} Λ)))]
variable [MonoidalCategory (DerivedCategory (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ)))]
variable [MonoidalClosed (DerivedCategory (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ)))]

variable [(etaleDerivedPushforward (Over.hom P.obj.right) :
    DerivedCategory (Sheaf (smallEtaleTopology (Over.left P.obj.right)) (ModuleCat.{u} Λ)) ⥤ DerivedCategory (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ))).LaxMonoidal]

end Conditional

variable {Λ : Type u} [CommRing Λ]

  {Y : Scheme.{u}} (X : Over Y)
  [IsSeparated X.hom] [Scheme.Hom.FiniteType X.hom]
  [CompactSpace Y] [QuasiSeparatedSpace Y]
  [CompactSpace X.left] [QuasiSeparatedSpace X.left]
  (P : Compactification.Of Y X)
  [sX : HasSheafify (smallEtaleTopology X.left) (ModuleCat.{u} Λ)]
  [∀ U : X.left.Etale,
  HasWeakSheafify ((smallEtaleTopology X.left).over U) (ModuleCat.{u} Λ)]
  [HasDerivedCategory (Sheaf (smallEtaleTopology X.left) (ModuleCat.{u} Λ))]
  [sP : HasSheafify (smallEtaleTopology (Over.left P.obj.right)) (ModuleCat.{u} Λ)]
  [∀ U : (Over.left P.obj.right).Etale,
  HasWeakSheafify ((smallEtaleTopology (Over.left P.obj.right)).over U) (ModuleCat.{u} Λ)]
  [HasDerivedCategory
  (Sheaf (smallEtaleTopology (Over.left P.obj.right)) (ModuleCat.{u} Λ))]
  [sY : HasSheafify (smallEtaleTopology Y) (ModuleCat.{u} Λ)]
  [∀ U : Y.Etale,
  HasWeakSheafify ((smallEtaleTopology Y).over U) (ModuleCat.{u} Λ)]
  [HasDerivedCategory (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ))]
  [∀ F : X.left.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
  (etaleRestriction (Compactification.Of.ι P)).op.HasLeftKanExtension F]

  [aP : (etaleModulePushforward (Over.hom P.obj.right) Λ).Additive]
  [HasRightDerivedFunctor
  (@RightDerived.Cochain.toDerived
    (Sheaf (smallEtaleTopology (Over.left P.obj.right)) (ModuleCat.{u} Λ)) (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ))
    inferInstance inferInstance inferInstance inferInstance inferInstance
    ((smallEtalePullback (Over.hom P.obj.right)).sheafPushforwardContinuous
      (ModuleCat.{u} Λ) (smallEtaleTopology Y)
      (smallEtaleTopology (Over.left P.obj.right))) aP)
  (HomologicalComplex.quasiIso
    (Sheaf (smallEtaleTopology (Over.left P.obj.right)) (ModuleCat.{u} Λ))
    (ComplexShape.up ℤ))]
  [aX : (etaleModulePushforward X.hom Λ).Additive]
  [HasRightDerivedFunctor
  (@RightDerived.Cochain.toDerived
    (Sheaf (smallEtaleTopology X.left) (ModuleCat.{u} Λ)) (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ))
    inferInstance inferInstance inferInstance inferInstance inferInstance
    ((smallEtalePullback X.hom).sheafPushforwardContinuous
      (ModuleCat.{u} Λ) (smallEtaleTopology Y) (smallEtaleTopology X.left)) aX)
  (HomologicalComplex.quasiIso
    (Sheaf (smallEtaleTopology X.left) (ModuleCat.{u} Λ))
    (ComplexShape.up ℤ))]

  [aJ : (etaleModulePushforward (Compactification.Of.ι P) Λ).Additive]
  [PreservesFiniteLimits
  (((smallEtalePullback (Compactification.Of.ι P)).sheafPushforwardContinuous (ModuleCat.{u} Λ) (smallEtaleTopology (Over.left P.obj.right)) (smallEtaleTopology X.left)))]
  [(etaleModulePushforward
    (Compactification.Of.ι P ≫ Over.hom P.obj.right) Λ).Additive]
  [aComp : (((smallEtalePullback (Compactification.Of.ι P)).sheafPushforwardContinuous (ModuleCat.{u} Λ) (smallEtaleTopology (Over.left P.obj.right)) (smallEtaleTopology X.left)) ⋙
    ((smallEtalePullback (Over.hom P.obj.right)).sheafPushforwardContinuous (ModuleCat.{u} Λ) (smallEtaleTopology Y) (smallEtaleTopology (Over.left P.obj.right)))).Additive]
  [HasRightDerivedFunctor
  (@RightDerived.Cochain.toDerived
    (Sheaf (smallEtaleTopology X.left) (ModuleCat.{u} Λ)) (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ))
    inferInstance inferInstance inferInstance inferInstance inferInstance
    (((smallEtalePullback (Compactification.Of.ι P)).sheafPushforwardContinuous (ModuleCat.{u} Λ) (smallEtaleTopology (Over.left P.obj.right)) (smallEtaleTopology X.left)) ⋙
      ((smallEtalePullback (Over.hom P.obj.right)).sheafPushforwardContinuous (ModuleCat.{u} Λ) (smallEtaleTopology Y) (smallEtaleTopology (Over.left P.obj.right)))) aComp)
  (HomologicalComplex.quasiIso
    (Sheaf (smallEtaleTopology X.left) (ModuleCat.{u} Λ))
    (ComplexShape.up ℤ))]
  [HasRightDerivedFunctor
  (@RightDerived.Cochain.toDerived
    (Sheaf (smallEtaleTopology X.left) (ModuleCat.{u} Λ)) (Sheaf (smallEtaleTopology (Over.left P.obj.right)) (ModuleCat.{u} Λ))
    inferInstance inferInstance inferInstance inferInstance inferInstance
    (((smallEtalePullback (Compactification.Of.ι P)).sheafPushforwardContinuous (ModuleCat.{u} Λ) (smallEtaleTopology (Over.left P.obj.right)) (smallEtaleTopology X.left))) aJ)
  (HomologicalComplex.quasiIso
    (Sheaf (smallEtaleTopology X.left) (ModuleCat.{u} Λ)) (ComplexShape.up ℤ))]

section Normalized

variable 

  [mP : MonoidalCategory (DerivedCategory (Sheaf (smallEtaleTopology (Over.left P.obj.right)) (ModuleCat.{u} Λ)))]
  [MonoidalClosed (DerivedCategory (Sheaf (smallEtaleTopology (Over.left P.obj.right)) (ModuleCat.{u} Λ)))]
  [mY : MonoidalCategory (DerivedCategory (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ)))]
  [MonoidalClosed (DerivedCategory (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ)))]
  [((smallEtaleTopology X.left).W (A := ModuleCat.{u} Λ)).IsMonoidal]
  [@MonoidalPreadditive (Sheaf (smallEtaleTopology X.left) (ModuleCat.{u} Λ))
    inferInstance inferInstance (@Sheaf.moduleSheafMonoidalCategory _ _ (smallEtaleTopology X.left) Λ
    inferInstance sX.isRightAdjoint inferInstance)]
  [∀ A B : GradedObject ℤ (Sheaf (smallEtaleTopology X.left) (ModuleCat.{u} Λ)),
  @GradedObject.HasTensor ℤ inferInstance _ inferInstance
    (@Sheaf.moduleSheafMonoidalCategory _ _ (smallEtaleTopology X.left) Λ
    inferInstance sX.isRightAdjoint inferInstance) A B]
  [∀ A B C : GradedObject ℤ (Sheaf (smallEtaleTopology X.left) (ModuleCat.{u} Λ)),
  @GradedObject.HasGoodTensor₁₂Tensor ℤ inferInstance _ inferInstance
    (@Sheaf.moduleSheafMonoidalCategory _ _ (smallEtaleTopology X.left) Λ
    inferInstance sX.isRightAdjoint inferInstance) A B C]
  [∀ A B C : GradedObject ℤ (Sheaf (smallEtaleTopology X.left) (ModuleCat.{u} Λ)),
  @GradedObject.HasGoodTensorTensor₂₃ ℤ inferInstance _ inferInstance
    (@Sheaf.moduleSheafMonoidalCategory _ _ (smallEtaleTopology X.left) Λ
    inferInstance sX.isRightAdjoint inferInstance) A B C]
  [∀ A B C D : GradedObject ℤ (Sheaf (smallEtaleTopology X.left) (ModuleCat.{u} Λ)),
  @GradedObject.HasTensor₄ObjExt ℤ inferInstance _ inferInstance
    (@Sheaf.moduleSheafMonoidalCategory _ _ (smallEtaleTopology X.left) Λ
    inferInstance sX.isRightAdjoint inferInstance) A B C D]
  
  [((smallEtaleTopology (Over.left P.obj.right)).W (A := ModuleCat.{u} Λ)).IsMonoidal]
  [@MonoidalPreadditive (Sheaf (smallEtaleTopology (Over.left P.obj.right)) (ModuleCat.{u} Λ))
    inferInstance inferInstance (@Sheaf.moduleSheafMonoidalCategory _ _ (smallEtaleTopology (Over.left P.obj.right)) Λ
    inferInstance sP.isRightAdjoint inferInstance)]
  [∀ A B : GradedObject ℤ (Sheaf (smallEtaleTopology (Over.left P.obj.right)) (ModuleCat.{u} Λ)),
  @GradedObject.HasTensor ℤ inferInstance _ inferInstance
    (@Sheaf.moduleSheafMonoidalCategory _ _ (smallEtaleTopology (Over.left P.obj.right)) Λ
    inferInstance sP.isRightAdjoint inferInstance) A B]
  [∀ A B C : GradedObject ℤ (Sheaf (smallEtaleTopology (Over.left P.obj.right)) (ModuleCat.{u} Λ)),
  @GradedObject.HasGoodTensor₁₂Tensor ℤ inferInstance _ inferInstance
    (@Sheaf.moduleSheafMonoidalCategory _ _ (smallEtaleTopology (Over.left P.obj.right)) Λ
    inferInstance sP.isRightAdjoint inferInstance) A B C]
  [∀ A B C : GradedObject ℤ (Sheaf (smallEtaleTopology (Over.left P.obj.right)) (ModuleCat.{u} Λ)),
  @GradedObject.HasGoodTensorTensor₂₃ ℤ inferInstance _ inferInstance
    (@Sheaf.moduleSheafMonoidalCategory _ _ (smallEtaleTopology (Over.left P.obj.right)) Λ
    inferInstance sP.isRightAdjoint inferInstance) A B C]
  [∀ A B C D : GradedObject ℤ (Sheaf (smallEtaleTopology (Over.left P.obj.right)) (ModuleCat.{u} Λ)),
  @GradedObject.HasTensor₄ObjExt ℤ inferInstance _ inferInstance
    (@Sheaf.moduleSheafMonoidalCategory _ _ (smallEtaleTopology (Over.left P.obj.right)) Λ
    inferInstance sP.isRightAdjoint inferInstance) A B C D]
  
  [((smallEtaleTopology Y).W (A := ModuleCat.{u} Λ)).IsMonoidal]
  [@MonoidalPreadditive (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ))
    inferInstance inferInstance (@Sheaf.moduleSheafMonoidalCategory _ _ (smallEtaleTopology Y) Λ
    inferInstance sY.isRightAdjoint inferInstance)]
  [∀ A B : GradedObject ℤ (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ)),
  @GradedObject.HasTensor ℤ inferInstance _ inferInstance
    (@Sheaf.moduleSheafMonoidalCategory _ _ (smallEtaleTopology Y) Λ
    inferInstance sY.isRightAdjoint inferInstance) A B]
  [∀ A B C : GradedObject ℤ (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ)),
  @GradedObject.HasGoodTensor₁₂Tensor ℤ inferInstance _ inferInstance
    (@Sheaf.moduleSheafMonoidalCategory _ _ (smallEtaleTopology Y) Λ
    inferInstance sY.isRightAdjoint inferInstance) A B C]
  [∀ A B C : GradedObject ℤ (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ)),
  @GradedObject.HasGoodTensorTensor₂₃ ℤ inferInstance _ inferInstance
    (@Sheaf.moduleSheafMonoidalCategory _ _ (smallEtaleTopology Y) Λ
    inferInstance sY.isRightAdjoint inferInstance) A B C]
  [∀ A B C D : GradedObject ℤ (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ)),
  @GradedObject.HasTensor₄ObjExt ℤ inferInstance _ inferInstance
    (@Sheaf.moduleSheafMonoidalCategory _ _ (smallEtaleTopology Y) Λ
    inferInstance sY.isRightAdjoint inferInstance) A B C D]

end Normalized

end AlgebraicGeometry.Scheme.Etale

end

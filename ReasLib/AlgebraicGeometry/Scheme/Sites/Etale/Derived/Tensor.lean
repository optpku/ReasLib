/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Universe
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived.ZMod
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Bifunctor
public import Mathlib.CategoryTheory.Localization.Prod

/-!
# Tensor comparison for étale direct image

For sheaves of modules over `ZMod n`, `zmodSheafPushforwardTensorHom`
maps the tensor product of two direct images to the direct image of
their tensor product. It is induced by restriction of presheaves and
the sheafification adjunction. The module also records the tensor
hypotheses on graded sheaves, homotopy categories and derived
categories of the source and target.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.Sheaf CategoryTheory.DerivedCategory
open CategoryTheory.Adjunction.Derived ComplexShape

noncomputable section

universe u w

namespace AlgebraicGeometry.Scheme.Etale

variable {A B : Scheme.{u}} (p : A ⟶ B) (n : ℕ)
variable [(A.smallEtaleTopology.W (A := ModuleCat.{u} (ZMod n))).IsMonoidal]
variable [(B.smallEtaleTopology.W (A := ModuleCat.{u} (ZMod n))).IsMonoidal]

/-- Direct image carries a canonical tensor comparison induced by restriction of
presheaves and the universal map of sheafification. -/
def zmodSheafPushforwardTensorHom
    (F G : Sheaf A.smallEtaleTopology (ModuleCat.{u} (ZMod n))) :
    (zmodSheafPushforward p n).obj F ⊗ (zmodSheafPushforward p n).obj G ⟶
      (zmodSheafPushforward p n).obj (F ⊗ G) :=
  let adj := sheafificationAdjunction B.smallEtaleTopology (ModuleCat.{u} (ZMod n))
  let R := zmodSheafPushforward p n
  ((tensorIso (asIso (adj.counit.app (R.obj F))).symm
      (asIso (adj.counit.app (R.obj G))).symm) ≪≫
    Functor.Monoidal.μIso (presheafToSheaf B.smallEtaleTopology
      (ModuleCat.{u} (ZMod n))) (R.obj F).obj (R.obj G).obj).hom ≫
    ((sheafificationAdjunction B.smallEtaleTopology (ModuleCat.{u} (ZMod n))).homEquiv
      _ _).symm
      ((Functor.Monoidal.μIso
          ((Functor.whiskeringLeft _ _ (ModuleCat.{u} (ZMod n))).obj
            (smallEtalePullback p).op) F.obj G.obj).hom ≫
        Functor.whiskerLeft (smallEtalePullback p).op
          (((sheafificationAdjunction A.smallEtaleTopology
            (ModuleCat.{u} (ZMod n))).rightAdjointLaxMonoidal).μ F G))

variable [MonoidalPreadditive (Sheaf A.smallEtaleTopology (ModuleCat.{u} (ZMod n)))]
variable [MonoidalPreadditive (Sheaf B.smallEtaleTopology (ModuleCat.{u} (ZMod n)))]
variable [∀ G₁ G₂ : GradedObject ℤ
    (Sheaf A.smallEtaleTopology (ModuleCat.{u} (ZMod n))), GradedObject.HasTensor G₁ G₂]
variable [∀ G₁ G₂ : GradedObject ℤ
    (Sheaf B.smallEtaleTopology (ModuleCat.{u} (ZMod n))), GradedObject.HasTensor G₁ G₂]

variable [∀ G₁ G₂ G₃ : GradedObject ℤ (Sheaf A.smallEtaleTopology (ModuleCat.{u} (ZMod n))),
  GradedObject.HasGoodTensor₁₂Tensor G₁ G₂ G₃]
variable [∀ G₁ G₂ G₃ : GradedObject ℤ (Sheaf A.smallEtaleTopology (ModuleCat.{u} (ZMod n))),
  GradedObject.HasGoodTensorTensor₂₃ G₁ G₂ G₃]
variable [∀ G₁ G₂ G₃ G₄ : GradedObject ℤ (Sheaf A.smallEtaleTopology (ModuleCat.{u} (ZMod n))),
  GradedObject.HasTensor₄ObjExt G₁ G₂ G₃ G₄]
variable [HomotopyCategory.Koszul.TensorDescends (C := (Sheaf A.smallEtaleTopology (ModuleCat.{u} (ZMod n))))]
variable [∀ G₁ G₂ G₃ : GradedObject ℤ (Sheaf B.smallEtaleTopology (ModuleCat.{u} (ZMod n))),
  GradedObject.HasGoodTensor₁₂Tensor G₁ G₂ G₃]
variable [∀ G₁ G₂ G₃ : GradedObject ℤ (Sheaf B.smallEtaleTopology (ModuleCat.{u} (ZMod n))),
  GradedObject.HasGoodTensorTensor₂₃ G₁ G₂ G₃]
variable [∀ G₁ G₂ G₃ G₄ : GradedObject ℤ (Sheaf B.smallEtaleTopology (ModuleCat.{u} (ZMod n))),
  GradedObject.HasTensor₄ObjExt G₁ G₂ G₃ G₄]
variable [HomotopyCategory.Koszul.TensorDescends (C := (Sheaf B.smallEtaleTopology (ModuleCat.{u} (ZMod n))))]

variable [HasDerivedCategory.{w} (Sheaf A.smallEtaleTopology (ModuleCat.{u} (ZMod n)))]
variable [HasDerivedCategory.{w} (Sheaf B.smallEtaleTopology (ModuleCat.{u} (ZMod n)))]

variable [DerivedTensor.Bifunctor.Has
    (C := Sheaf A.smallEtaleTopology (ModuleCat.{u} (ZMod n)))]
variable [DerivedTensor.Bifunctor.Has
    (C := Sheaf B.smallEtaleTopology (ModuleCat.{u} (ZMod n)))]

end AlgebraicGeometry.Scheme.Etale

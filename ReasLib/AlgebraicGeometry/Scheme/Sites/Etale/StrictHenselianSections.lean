/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Henselization.Neighborhood
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.SectionsPullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.InverseImageStalk
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Adjunction.CompositionIso

/-!
# Sections at schemes over the étale base

For a morphism `p : X ⟶ S`, `strictHenselianSections` evaluates the pointwise left
Kan extension of an étale sheaf's underlying presheaf at `X` over `S`.
The input `p` may be any morphism to `S`.
-/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe u v w

@[expose] public section

set_option backward.privateInPublic true

noncomputable section

namespace AlgebraicGeometry.Scheme

variable (A : Type w) [Category.{v} A]
variable [HasColimitsOfSize.{u, u + 1} A] [HasColimitsOfSize.{u, u} A]

/-- Étale presheaves admit pointwise left Kan extensions to schemes over the base. -/
private abbrev sectionsExtensionExists (S : Scheme.{u}) (P : S.Etaleᵒᵖ ⥤ A) :
    (Etale.forget S).op.HasLeftKanExtension P :=
  (@Functor.pointwiseLeftKanExtensionIsUniversal _ _ _ _ _ _
    (Etale.forget S).op P (fun Y ↦ @HasColimitsOfShape.has_colimit _ _ _ _
      (HasColimitsOfSize.has_colimits_of_shape (C := A)
        (CostructuredArrow (Etale.forget S).op Y)) _)).hasInitial

/-- Evaluation of the étale presheaf's left Kan extension at a scheme over the base. -/
def strictHenselianSections {S X : Scheme.{u}} (p : X ⟶ S) :
    Sheaf S.smallEtaleTopology A ⥤ A :=
  sheafToPresheaf S.smallEtaleTopology A ⋙ (@Functor.lan _ _ _ _ (Etale.forget S).op _ _ (sectionsExtensionExists A S)) ⋙
    (CategoryTheory.evaluation (Over S)ᵒᵖ A).obj (op (Over.mk p))

section GenuineSections

variable [HasProducts.{u} A]
variable [∀ X : Scheme.{u}, HasWeakSheafify X.smallEtaleTopology A]

/-- Small étale base change admits pointwise left Kan extensions of coefficient presheaves. -/
private abbrev pullbackExtensionExists {X Y : Scheme.{u}} (f : X ⟶ Y)
    (P : Y.Etaleᵒᵖ ⥤ A) : (smallEtalePullback f).op.HasLeftKanExtension P :=
  (@Functor.pointwiseLeftKanExtensionIsUniversal _ _ _ _ _ _
    (smallEtalePullback f).op P (fun U ↦ @HasColimitsOfShape.has_colimit _ _ _ _
      (HasColimitsOfSize.has_colimits_of_shape (C := A)
        (CostructuredArrow (smallEtalePullback f).op U)) _)).hasInitial

/-- Evaluation at the identity object of the small étale site. -/
private def identitySections (X : Scheme.{u}) : Sheaf X.smallEtaleTopology A ⥤ A :=
  sheafToPresheaf X.smallEtaleTopology A ⋙
    (CategoryTheory.evaluation X.Etaleᵒᵖ A).obj
      (op (MorphismProperty.Over.mk _ (𝟙 X) inferInstance))

end GenuineSections

end AlgebraicGeometry.Scheme

end

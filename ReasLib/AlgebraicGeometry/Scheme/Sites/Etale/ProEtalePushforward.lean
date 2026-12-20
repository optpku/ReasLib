/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.Algebra.Homology.DerivedCategory.Plus
public import Mathlib.CategoryTheory.Adjunction.CompositionIso
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback
public import ReasLib.CategoryTheory.Adjunction.BaseChange
public import ReasLib.CategoryTheory.Adjunction.Derived.Bounded
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Composition
public import ReasLib.CategoryTheory.Functor.Exactness.Composition
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Derived
public import ReasLib.AlgebraicGeometry.Scheme.ProEtale.ModulePullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ProEtaleComparison

/-!
# Étale-to-pro-étale pushforward comparison

The commutative square of small sites induced by a scheme morphism `f : X ⟶ Y`,
the inverse-image identification `ε⁻¹ ∘ f_étale⁻¹ ≅ f_proétale⁻¹ ∘ ε⁻¹`, and the
canonical Sites/mate arrows `ε⁻¹ ∘ f_* ⟶ f_* ∘ ε⁻¹` on sheaves of sets and on
`D⁺` of abelian sheaves.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.ProEt

noncomputable section

universe u u₁ v₁

namespace AlgebraicGeometry.Scheme

variable {X Y : Scheme.{u}}

/-- Underlying scheme of the two paths around the étale/pro-étale site square. -/
def etaleToProEt_baseChangeIso_app_left (f : X ⟶ Y) (U : Y.Etale) :
    ((etaleToProEt Y ⋙ baseChange f).obj U).left ≅
      ((smallEtalePullback f ⋙ etaleToProEt X).obj U).left :=
  Iso.refl _

section Coefficients

variable (A : Type u₁) [Category.{v₁} A]
variable (f : X ⟶ Y)
variable [∀ F : Y.Etaleᵒᵖ ⥤ A, (etaleToProEt Y).op.HasLeftKanExtension F]
variable [∀ F : X.Etaleᵒᵖ ⥤ A, (etaleToProEt X).op.HasLeftKanExtension F]
variable [∀ F : Y.Etaleᵒᵖ ⥤ A, (smallEtalePullback f).op.HasLeftKanExtension F]
variable [∀ F : Y.ProEtᵒᵖ ⥤ A, (baseChange f).op.HasLeftKanExtension F]
variable [HasWeakSheafify X.smallEtaleTopology A]
variable [HasWeakSheafify (topology X) A] [HasWeakSheafify (topology Y) A]

/-- Direct image of coefficient-`A` sheaves along `f_étale`. -/
abbrev smallEtaleSheafPushforward :
    Sheaf X.smallEtaleTopology A ⥤ Sheaf Y.smallEtaleTopology A :=
  (smallEtalePullback f).sheafPushforwardContinuous A
    Y.smallEtaleTopology X.smallEtaleTopology

/-- Inverse image of coefficient-`A` sheaves along `f_étale`. -/
abbrev smallEtaleSheafPullback :
    Sheaf Y.smallEtaleTopology A ⥤ Sheaf X.smallEtaleTopology A :=
  (smallEtalePullback f).sheafPullback A
    Y.smallEtaleTopology X.smallEtaleTopology

end Coefficients

section Abelian

variable (f : X ⟶ Y)
variable [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u + 1}]
variable [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u + 1}]
variable [HasSheafify (topology X) AddCommGrpCat.{u + 1}]
variable [HasSheafify (topology Y) AddCommGrpCat.{u + 1}]
variable [∀ F : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{u + 1},
  (etaleToProEt Y).op.HasLeftKanExtension F]
variable [∀ F : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u + 1},
  (etaleToProEt X).op.HasLeftKanExtension F]
variable [∀ F : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{u + 1},
  (smallEtalePullback f).op.HasLeftKanExtension F]
variable [∀ F : Y.ProEtᵒᵖ ⥤ AddCommGrpCat.{u + 1},
  (baseChange f).op.HasLeftKanExtension F]

end Abelian

section PushforwardComparison

variable (f : X ⟶ Y)

end PushforwardComparison

end AlgebraicGeometry.Scheme


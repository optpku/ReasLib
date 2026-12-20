/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Module.DerivedSections
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.AbelianPullback
public import ReasLib.CategoryTheory.Sites.Pullback.SheafCompose

/-!
# Inverse image of étale sheaves of modules

For sheaves of modules over a fixed ring on the small étale site, the two
composites of inverse-image functors around a cartesian square of schemes
are naturally isomorphic. The module also constructs the comparison
isomorphism between taking inverse image and forgetting the module structure
when the forgetful functor preserves the relevant left Kan extensions and
sheafification.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Functor
open CategoryTheory.Limits
open AlgebraicGeometry
open CategoryTheory.Sheaf
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

/-- The inverse-image square of module sheaves associated to a cartesian square
of schemes. -/
def etaleModuleSheafPullback_square {X Y X' Y' : Scheme.{u}}
    (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X)
    (h_cart : IsPullback g' f' f g) (Λ : Type u) [Ring Λ]
    [HasWeakSheafify Y'.smallEtaleTopology (ModuleCat.{u} Λ)]
    [HasWeakSheafify X'.smallEtaleTopology (ModuleCat.{u} Λ)]
    [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{u} Λ)]
    [∀ P : Y.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
      (smallEtalePullback g).op.HasLeftKanExtension P]
    [∀ P : Y'.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
      (smallEtalePullback f').op.HasLeftKanExtension P]
    [∀ P : Y.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
      (smallEtalePullback f).op.HasLeftKanExtension P]
    [∀ P : X.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
      (smallEtalePullback g').op.HasLeftKanExtension P]
    [∀ P : Y.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
      (smallEtalePullback (f' ≫ g)).op.HasLeftKanExtension P]
    [∀ P : Y.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
      (smallEtalePullback (g' ≫ f)).op.HasLeftKanExtension P] :
    Sheaf.smallEtaleInverseImage g (ModuleCat.{u} Λ) ⋙ Sheaf.smallEtaleInverseImage f' (ModuleCat.{u} Λ) ≅
      Sheaf.smallEtaleInverseImage f (ModuleCat.{u} Λ) ⋙ Sheaf.smallEtaleInverseImage g' (ModuleCat.{u} Λ) :=
  Hom.etaleModuleSheafPullback_comp Λ g f' ≪≫
    Hom.etaleModuleSheafPullback_congr Λ h_cart.w.symm ≪≫
    (Hom.etaleModuleSheafPullback_comp Λ f g').symm

/-- Inverse image of module sheaves commutes with forgetting coefficients. -/
def etaleModuleSheafPullback_compSheafComposeIso {A B : Scheme.{u}}
    (h : A ⟶ B) (Λ : Type u) [Ring Λ]
    [HasWeakSheafify A.smallEtaleTopology (ModuleCat.{u} Λ)]
    [HasWeakSheafify A.smallEtaleTopology AddCommGrpCat.{u}]
    [A.smallEtaleTopology.HasSheafCompose
      (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
    [B.smallEtaleTopology.HasSheafCompose
      (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
    [A.smallEtaleTopology.PreservesSheafification
      (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
    [∀ P : B.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
      (smallEtalePullback h).op.HasLeftKanExtension P]
    [∀ P : B.Etaleᵒᵖ ⥤ AddCommGrpCat.{u},
      (smallEtalePullback h).op.HasLeftKanExtension P]
    [(forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).PreservesLeftKanExtensions
      (smallEtalePullback h).op] :
    Sheaf.smallEtaleInverseImage h (ModuleCat.{u} Λ) ⋙
        sheafCompose A.smallEtaleTopology
          (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}) ≅
      sheafCompose B.smallEtaleTopology
          (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}) ⋙
        etaleAbelianSheafPullback h :=
  Functor.sheafPullback.compSheafComposeIso (smallEtalePullback h)
    (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})
    B.smallEtaleTopology A.smallEtaleTopology

end AlgebraicGeometry.Scheme.Etale

end

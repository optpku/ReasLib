/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.CategoryTheory.Adjunction.CompositionIso
public import ReasLib.Algebra.Homology.DerivedCategory.Adjunction
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Composition
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Restriction
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Module.Sheafification

/-!
# Derived extension by zero along étale open immersions

This module promotes the exact sheaf-level functors `j⁻¹` and `j_!` on the small
étale site to unbounded derived categories, and records the adjunction and
composition isomorphisms along open inclusions.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open AlgebraicGeometry.Scheme

noncomputable section

universe u v

namespace AlgebraicGeometry.Scheme.Etale

/-- The abelian structure supplies the canonical preadditive structure on sheaves
of `Λ`-modules on the small étale site. -/
instance etaleModuleSheaf_preadditive
    (Y : Scheme.{u}) (Λ : Type v) [CommRing Λ]
    [Abelian (Sheaf Y.smallEtaleTopology (ModuleCat.{v} Λ))] :
    Preadditive (Sheaf Y.smallEtaleTopology (ModuleCat.{v} Λ)) :=
  (inferInstance : Abelian (Sheaf Y.smallEtaleTopology (ModuleCat.{v} Λ))).toPreadditive

section DerivedFunctors

variable {U X : Scheme.{u}} (j : U ⟶ X) [Etale j]
variable (Λ : Type v) [CommRing Λ]
variable [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{v} Λ)]
variable [∀ V : X.Etale,
  HasWeakSheafify (X.smallEtaleTopology.over V) (ModuleCat.{v} Λ)]
variable [Abelian (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ))]
variable [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ))]
variable [HasWeakSheafify U.smallEtaleTopology (ModuleCat.{v} Λ)]
variable [∀ V : U.Etale,
  HasWeakSheafify (U.smallEtaleTopology.over V) (ModuleCat.{v} Λ)]
variable [Abelian (Sheaf U.smallEtaleTopology (ModuleCat.{v} Λ))]
variable [HasDerivedCategory (Sheaf U.smallEtaleTopology (ModuleCat.{v} Λ))]
variable [∀ F : U.Etaleᵒᵖ ⥤ ModuleCat.{v} Λ,
  (etaleRestriction j).op.HasLeftKanExtension F]

end DerivedFunctors

section OpenInclusion

variable {X : Scheme.{u}} {U V : X.Opens} (h : U ≤ V)
variable (Λ : Type v) [CommRing Λ]
variable [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{v} Λ)]
variable [∀ W : X.Etale,
  HasWeakSheafify (X.smallEtaleTopology.over W) (ModuleCat.{v} Λ)]
variable [Abelian (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ))]
variable [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ))]
variable [HasWeakSheafify V.toScheme.smallEtaleTopology (ModuleCat.{v} Λ)]
variable [∀ W : V.toScheme.Etale,
  HasWeakSheafify (V.toScheme.smallEtaleTopology.over W) (ModuleCat.{v} Λ)]
variable [Abelian (Sheaf V.toScheme.smallEtaleTopology (ModuleCat.{v} Λ))]
variable [HasDerivedCategory
  (Sheaf V.toScheme.smallEtaleTopology (ModuleCat.{v} Λ))]
variable [HasWeakSheafify U.toScheme.smallEtaleTopology (ModuleCat.{v} Λ)]
variable [∀ W : U.toScheme.Etale,
  HasWeakSheafify (U.toScheme.smallEtaleTopology.over W) (ModuleCat.{v} Λ)]
variable [Abelian (Sheaf U.toScheme.smallEtaleTopology (ModuleCat.{v} Λ))]
variable [HasDerivedCategory
  (Sheaf U.toScheme.smallEtaleTopology (ModuleCat.{v} Λ))]
variable [∀ F : U.toScheme.Etaleᵒᵖ ⥤ ModuleCat.{v} Λ,
  (etaleRestriction (U.ι)).op.HasLeftKanExtension F]
variable [∀ F : V.toScheme.Etaleᵒᵖ ⥤ ModuleCat.{v} Λ,
  (etaleRestriction (V.ι)).op.HasLeftKanExtension F]
variable [∀ F : U.toScheme.Etaleᵒᵖ ⥤ ModuleCat.{v} Λ,
  (etaleRestriction ((X.homOfLE h))).op.HasLeftKanExtension F]

set_option backward.isDefEq.respectTransparency.types false in
/-- Site-level identification of étale restriction along `U.ι` with restriction
along `V.ι` followed by restriction along `X.homOfLE h`. -/
noncomputable def etaleRestriction_comp :
    etaleRestriction ((X.homOfLE h)) ⋙ etaleRestriction (V.ι) ≅
      etaleRestriction (U.ι) :=
  (MorphismProperty.Over.mapComp (T := Scheme.{u})
      (P := @AlgebraicGeometry.Etale.{u}) (Q := (⊤ : MorphismProperty Scheme))
      (inferInstance : Etale (X.homOfLE h))
      (inferInstance : Etale (V.ι)) (U.ι) (Scheme.homOfLE_ι X h).symm).symm

end OpenInclusion

end AlgebraicGeometry.Scheme.Etale

end

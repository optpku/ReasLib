/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived.ExtensionByZero

/-!
# Mayer–Vietoris maps for étale derived extension by zero

This module packages the two canonical maps in the lower-shriek Mayer–Vietoris
triangle on `D(X_étale, Λ)` associated to a pair of opens.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Pretriangulated
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Etale
open Functor

noncomputable section

universe u v

namespace AlgebraicGeometry.Scheme.Etale

section NestedOpens

variable {X : Scheme.{u}} {W U : X.Opens} (h : W ≤ U)
variable (Λ : Type v) [CommRing Λ]
variable [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{v} Λ)]
variable [∀ V : X.Etale,
  HasWeakSheafify (X.smallEtaleTopology.over V) (ModuleCat.{v} Λ)]
variable [Abelian (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ))]
variable [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ))]
variable [HasWeakSheafify U.toScheme.smallEtaleTopology (ModuleCat.{v} Λ)]
variable [∀ V : U.toScheme.Etale,
  HasWeakSheafify (U.toScheme.smallEtaleTopology.over V) (ModuleCat.{v} Λ)]
variable [Abelian (Sheaf U.toScheme.smallEtaleTopology (ModuleCat.{v} Λ))]
variable [HasDerivedCategory (Sheaf U.toScheme.smallEtaleTopology (ModuleCat.{v} Λ))]
variable [HasWeakSheafify W.toScheme.smallEtaleTopology (ModuleCat.{v} Λ)]
variable [∀ V : W.toScheme.Etale,
  HasWeakSheafify (W.toScheme.smallEtaleTopology.over V) (ModuleCat.{v} Λ)]
variable [Abelian (Sheaf W.toScheme.smallEtaleTopology (ModuleCat.{v} Λ))]
variable [HasDerivedCategory (Sheaf W.toScheme.smallEtaleTopology (ModuleCat.{v} Λ))]
variable [∀ F : W.toScheme.Etaleᵒᵖ ⥤ ModuleCat.{v} Λ,
  (etaleRestriction (W.ι)).op.HasLeftKanExtension F]
variable [∀ F : U.toScheme.Etaleᵒᵖ ⥤ ModuleCat.{v} Λ,
  (etaleRestriction (U.ι)).op.HasLeftKanExtension F]
variable [∀ F : W.toScheme.Etaleᵒᵖ ⥤ ModuleCat.{v} Λ,
  (etaleRestriction ((X.homOfLE h))).op.HasLeftKanExtension F]

end NestedOpens

section TwoOpens

variable {X : Scheme.{u}} (U V : X.Opens)
variable (Λ : Type v) [CommRing Λ]
variable [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{v} Λ)]
variable [∀ W : X.Etale,
  HasWeakSheafify (X.smallEtaleTopology.over W) (ModuleCat.{v} Λ)]
variable [Abelian (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ))]
variable [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ))]
variable [HasWeakSheafify U.toScheme.smallEtaleTopology (ModuleCat.{v} Λ)]
variable [∀ W : U.toScheme.Etale,
  HasWeakSheafify (U.toScheme.smallEtaleTopology.over W) (ModuleCat.{v} Λ)]
variable [Abelian (Sheaf U.toScheme.smallEtaleTopology (ModuleCat.{v} Λ))]
variable [HasDerivedCategory (Sheaf U.toScheme.smallEtaleTopology (ModuleCat.{v} Λ))]
variable [HasWeakSheafify V.toScheme.smallEtaleTopology (ModuleCat.{v} Λ)]
variable [∀ W : V.toScheme.Etale,
  HasWeakSheafify (V.toScheme.smallEtaleTopology.over W) (ModuleCat.{v} Λ)]
variable [Abelian (Sheaf V.toScheme.smallEtaleTopology (ModuleCat.{v} Λ))]
variable [HasDerivedCategory (Sheaf V.toScheme.smallEtaleTopology (ModuleCat.{v} Λ))]
variable [HasWeakSheafify (U ⊓ V).toScheme.smallEtaleTopology (ModuleCat.{v} Λ)]
variable [∀ W : (U ⊓ V).toScheme.Etale,
  HasWeakSheafify ((U ⊓ V).toScheme.smallEtaleTopology.over W) (ModuleCat.{v} Λ)]
variable [Abelian (Sheaf (U ⊓ V).toScheme.smallEtaleTopology (ModuleCat.{v} Λ))]
variable [HasDerivedCategory
  (Sheaf (U ⊓ V).toScheme.smallEtaleTopology (ModuleCat.{v} Λ))]
variable [∀ F : U.toScheme.Etaleᵒᵖ ⥤ ModuleCat.{v} Λ,
  (etaleRestriction (U.ι)).op.HasLeftKanExtension F]
variable [∀ F : V.toScheme.Etaleᵒᵖ ⥤ ModuleCat.{v} Λ,
  (etaleRestriction (V.ι)).op.HasLeftKanExtension F]
variable [∀ F : (U ⊓ V).toScheme.Etaleᵒᵖ ⥤ ModuleCat.{v} Λ,
  (etaleRestriction ((U ⊓ V).ι)).op.HasLeftKanExtension F]
variable [∀ F : (U ⊓ V).toScheme.Etaleᵒᵖ ⥤ ModuleCat.{v} Λ,
  (etaleRestriction ((X.homOfLE (inf_le_left : U ⊓ V ≤ U)))).op.HasLeftKanExtension F]
variable [∀ F : (U ⊓ V).toScheme.Etaleᵒᵖ ⥤ ModuleCat.{v} Λ,
  (etaleRestriction ((X.homOfLE (inf_le_right : U ⊓ V ≤ V)))).op.HasLeftKanExtension F]

end TwoOpens

end AlgebraicGeometry.Scheme.Etale

end

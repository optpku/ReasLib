/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.GroupTheory.Torsion
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Cochain
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor

public import Mathlib.Algebra.Ring.ULift
public import Mathlib.Algebra.Homology.DerivedCategory.Plus
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Torsion

/-!
# Setup for the étale derived projection formula

The derived projection formula compares the tensor product of a derived
direct image with a complex on the base to the derived direct image of the
tensor product with that complex's pullback. This file records the monoidal
sheafification and cochain tensor product hypotheses on the source and target
small étale sites, both for general commutative coefficients and for
universe-lifted integer coefficients.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Functor
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open CategoryTheory.Sheaf
open CategoryTheory.DerivedCategory
open scoped CategoryTheory.DerivedCategory.DerivedTensor

noncomputable section

universe u v

namespace AlgebraicGeometry.Scheme.Etale

variable {X Y : Scheme.{u}} {Λ : Type v} [CommRing Λ]
variable [HasSheafify X.smallEtaleTopology (ModuleCat.{v} Λ)]
variable [HasSheafify Y.smallEtaleTopology (ModuleCat.{v} Λ)]
variable [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ))]
variable [HasDerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{v} Λ))]
variable [((X.smallEtaleTopology.W :
    MorphismProperty (X.Etaleᵒᵖ ⥤ ModuleCat.{v} Λ))).IsMonoidal]
variable [MonoidalPreadditive (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ))]
variable [((Y.smallEtaleTopology.W :
    MorphismProperty (Y.Etaleᵒᵖ ⥤ ModuleCat.{v} Λ))).IsMonoidal]
variable [MonoidalPreadditive (Sheaf Y.smallEtaleTopology (ModuleCat.{v} Λ))]
variable [∀ (K L : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ)) ℤ),
    HomologicalComplex.HasMapBifunctor K L
      (curriedTensor (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ))) (ComplexShape.up ℤ)]
variable [∀ (K L : CochainComplex (Sheaf Y.smallEtaleTopology (ModuleCat.{v} Λ)) ℤ),
    HomologicalComplex.HasMapBifunctor K L
      (curriedTensor (Sheaf Y.smallEtaleTopology (ModuleCat.{v} Λ))) (ComplexShape.up ℤ)]

end AlgebraicGeometry.Scheme.Etale

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}}
variable [HasSheafify X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))]
variable [HasSheafify Y.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))]
variable [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ)))]
variable [HasDerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ)))]
variable [((X.smallEtaleTopology.W :
    MorphismProperty (X.Etaleᵒᵖ ⥤ ModuleCat.{u} (ULift.{u} ℤ)))).IsMonoidal]
variable [MonoidalPreadditive (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ)))]
variable [((Y.smallEtaleTopology.W :
    MorphismProperty (Y.Etaleᵒᵖ ⥤ ModuleCat.{u} (ULift.{u} ℤ)))).IsMonoidal]
variable [MonoidalPreadditive (Sheaf Y.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ)))]
variable [∀ (K L : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))) ℤ),
    HomologicalComplex.HasMapBifunctor K L
      (curriedTensor (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ)))) (ComplexShape.up ℤ)]
variable [∀ (K L : CochainComplex (Sheaf Y.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))) ℤ),
    HomologicalComplex.HasMapBifunctor K L
      (curriedTensor (Sheaf Y.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ)))) (ComplexShape.up ℤ)]

variable [X.smallEtaleTopology.HasSheafCompose
    (forget₂ (ModuleCat.{u} (ULift.{u} ℤ)) AddCommGrpCat.{u})]

end AlgebraicGeometry.Scheme.Hom

end

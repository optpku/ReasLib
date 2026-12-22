/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Functor.Derived.Adjunction
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.CategoryTheory.Sites.Sheafification
public import ReasLib.Algebra.Homology.HomotopyCategory.Bounded.Basic
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Naturality
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Adjunction
public import Mathlib.GroupTheory.Torsion
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Additive
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Exact
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Composition
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalLeftDerived
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Cochain.ExactFirst
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Homotopy.Naturality
public import ReasLib.CategoryTheory.Sites.Pullback.SheafCompose
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Restriction
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Module.Sheafification
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived.Coefficients

/-!
# Change of coefficients on étale derived categories

Restriction of scalars along a ring map `φ : Λ1 →+* Λ2` is exact `sheafCompose` of
`ModuleCat.restrictScalars`. Extension of scalars is sheafification of pointwise
`ModuleCat.extendScalars`, then the total left derived functor.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Functor
open CategoryTheory.Sheaf
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open ComplexShape

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {Λ1 Λ2 : Type u} [CommRing Λ1] [CommRing Λ2] (φ : Λ1 →+* Λ2)

/-- Restriction of scalars on small-étale sheaves of modules along `φ`. -/
abbrev etaleModuleRestrictScalars (X : Scheme.{u})
    [X.smallEtaleTopology.HasSheafCompose (ModuleCat.restrictScalars φ)] :
    Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ2) ⥤
      Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ1) :=
  sheafCompose X.smallEtaleTopology (ModuleCat.restrictScalars φ)

/-- Restriction of scalars on étale sheaves is `sheafCompose` of
`ModuleCat.restrictScalars`. -/
theorem etaleModuleRestrictScalars_def (X : Scheme.{u})
    [X.smallEtaleTopology.HasSheafCompose (ModuleCat.restrictScalars φ)] :
    etaleModuleRestrictScalars φ X =
      sheafCompose X.smallEtaleTopology (ModuleCat.restrictScalars φ) :=
  rfl

/-- Extension of scalars on small-étale sheaves of modules along `φ`, obtained by
pointwise `ModuleCat.extendScalars` followed by sheafification. -/
def etaleModuleExtendScalars (X : Scheme.{u})
    [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{u} Λ2)] :
    Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ1) ⥤
      Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ2) :=
  Sheaf.composeAndSheafify X.smallEtaleTopology
    (ModuleCat.extendScalars.{u, u, u} φ)

/-- Underived étale extension of scalars sheafifies whiskered `ModuleCat.extendScalars`. -/
theorem etaleModuleExtendScalars_def (X : Scheme.{u})
    [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{u} Λ2)] :
    etaleModuleExtendScalars φ X =
      sheafToPresheaf X.smallEtaleTopology (ModuleCat.{u} Λ1) ⋙
        (Functor.whiskeringRight X.Etaleᵒᵖ (ModuleCat.{u} Λ1)
          (ModuleCat.{u} Λ2)).obj (ModuleCat.extendScalars.{u, u, u} φ) ⋙
        presheafToSheaf X.smallEtaleTopology (ModuleCat.{u} Λ2) :=
  rfl

/-- Sheaf-level extension of scalars is `composeAndSheafify` of `ModuleCat.extendScalars`. -/
theorem etaleModuleExtendScalars_composeAndSheafify (X : Scheme.{u})
    [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{u} Λ2)] :
    etaleModuleExtendScalars φ X =
      Sheaf.composeAndSheafify X.smallEtaleTopology
        (ModuleCat.extendScalars.{u, u, u} φ) :=
  rfl

/-- Extension of scalars is left adjoint to restriction of scalars on étale sheaves. -/
def etaleModuleExtendRestrictAdjunction (X : Scheme.{u})
    [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{u} Λ1)]
    [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{u} Λ2)]
    [X.smallEtaleTopology.HasSheafCompose (ModuleCat.restrictScalars φ)] :
    etaleModuleExtendScalars φ X ⊣ etaleModuleRestrictScalars φ X :=
  Sheaf.adjunction X.smallEtaleTopology
    (ModuleCat.extendRestrictScalarsAdj.{u, u, u} φ)

/-- The sheaf-level change-of-rings adjunction is `Sheaf.adjunction` of
`ModuleCat.extendRestrictScalarsAdj`. -/
theorem etaleModuleExtendRestrictAdjunction_eq (X : Scheme.{u})
    [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{u} Λ1)]
    [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{u} Λ2)]
    [X.smallEtaleTopology.HasSheafCompose (ModuleCat.restrictScalars φ)] :
    etaleModuleExtendRestrictAdjunction φ X =
      Sheaf.adjunction X.smallEtaleTopology
        (ModuleCat.extendRestrictScalarsAdj.{u, u, u} φ) :=
  rfl

end AlgebraicGeometry.Scheme.Etale

end

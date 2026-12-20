/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module
public import ReasLib.AlgebraicGeometry.Scheme.Sheaf.AffineBasis
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Homology.Embedding.Basic
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.CategoryTheory.Sites.Abelian
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat

/-!
# Module sheaves for derived global sections

For a commutative ring `A` and a scheme `Y`, this module identifies
topological sheaves of `A`-modules on `Y` with their presentation on the
site of opens via an additive functor. It then lifts the universe of the
module values and equips the resulting category of sheaves with its
canonical derived category for the study of derived global sections.
-/

@[expose] public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
namespace AlgebraicGeometry.Scheme.Modules.DerivedSections

variable (A : Type u) [CommRing A] (Y : Scheme.{u})

/-- The identity presentation change from topological sheaves to sheaves
on the opens site. It leaves every section and restriction map unchanged. -/
noncomputable def asSiteSheaf :
    TopCat.Sheaf (ModuleCat.{u} A) Y.toTopCat ⥤
      Sheaf (Opens.grothendieckTopology Y.toTopCat) (ModuleCat.{u} A) where
  obj M := M
  map f := f

/-- The identity presentation change is additive. -/
instance asSiteSheaf_additive : (asSiteSheaf A Y).Additive where
  map_add := by intros; rfl

/-- Canonical universe lifting of the actual A-module sheaves. -/
noncomputable def liftSheaf :
    TopCat.Sheaf (ModuleCat.{u} A) Y.toTopCat ⥤
      Sheaf (Opens.grothendieckTopology Y.toTopCat) (ModuleCat.{u + 1} A) :=
  asSiteSheaf A Y ⋙ sheafCompose _ (ModuleCat.uliftFunctor.{u + 1, u} A)

variable [HasSheafify (Opens.grothendieckTopology Y.toTopCat) (ModuleCat.{u + 1} A)]

/-- Use the canonical derived category of A-module sheaves, not the
derived category of their underlying abelian groups. -/
noncomputable instance sheafDerivedCategory :
    HasDerivedCategory (Sheaf (Opens.grothendieckTopology Y.toTopCat) (ModuleCat.{u + 1} A)) :=
  HasDerivedCategory.standard _

variable [HasGlobalSectionsFunctor (Opens.grothendieckTopology Y.toTopCat) (ModuleCat.{u + 1} A)]

variable [IsGrothendieckAbelian
  (Sheaf (Opens.grothendieckTopology Y.toTopCat) (ModuleCat.{u + 1} A))]

end AlgebraicGeometry.Scheme.Modules.DerivedSections

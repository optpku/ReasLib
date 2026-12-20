/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Module.MinimalAxioms
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Topology.Sheaves.Functors
public import ReasLib.CategoryTheory.InverseSystem.Sequential
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Cohomology of sheaves of modules

This leaf packages site cohomology of sheaves of modules through the underlying additive sheaf,
and the resulting sequential inverse systems of cohomology groups.
-/

@[expose] public section

open Opposite

noncomputable section

universe u v w

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {A : Type w} [CommRing A]
variable [HasWeakSheafify J (ModuleCat.{max u v w} A)]
variable [HasSheafify J AddCommGrpCat.{max u v w}]
variable [HasExt (Sheaf J AddCommGrpCat.{max u v w})]
variable [J.HasSheafCompose
  (forget₂ (ModuleCat.{max u v w} A) AddCommGrpCat.{max u v w})]

/-- The degree-`p` site cohomology functor on sheaves of `A`-modules, computed after forgetting
to additive sheaves. -/
abbrev siteModuleCohomologyFunctor (p : ℕ) :
    Sheaf J (ModuleCat A) ⥤ AddCommGrpCat.{max u v w} :=
  sheafCompose J (forget₂ (ModuleCat A) AddCommGrpCat) ⋙ Sheaf.functorH J p

/-- The sequential inverse system obtained by applying degree-`p` module-sheaf cohomology at
every stage. -/
abbrev siteModuleCohomologyTower
    (ℱ : SequentialInverseSystem (Sheaf J (ModuleCat A))) (p : ℕ) :
    SequentialInverseSystem AddCommGrpCat.{max u v w} :=
  ℱ ⋙ siteModuleCohomologyFunctor p

/-! ## The canonical module-valued cohomology functor -/

/-- Scalar multiplication on a sheaf of `A`-modules as a canonical endomorphism. -/
abbrev moduleSheafScalarEndomorphism
    (a : A) (ℱ : Sheaf J (ModuleCat A)) : ℱ ⟶ ℱ :=
  a • 𝟙 ℱ

/-- The action of `A` on site cohomology induced by scalar endomorphisms of a module sheaf. -/
abbrev siteModuleCohomologySMul
    (p : ℕ) (ℱ : Sheaf J (ModuleCat A)) (a : A) :
    ((siteModuleCohomologyFunctor p).obj ℱ) →
      ((siteModuleCohomologyFunctor p).obj ℱ) :=
  ((siteModuleCohomologyFunctor p).map
    (moduleSheafScalarEndomorphism a ℱ)).hom

/-- Site cohomology has the scalar action induced by scalar endomorphisms of module sheaves. -/
instance siteModuleCohomologySMul_inst
    (p : ℕ) (ℱ : Sheaf J (ModuleCat A)) :
    SMul A ((siteModuleCohomologyFunctor p).obj ℱ) where
  smul := siteModuleCohomologySMul p ℱ

namespace SiteModuleCohomology

end SiteModuleCohomology

end CategoryTheory

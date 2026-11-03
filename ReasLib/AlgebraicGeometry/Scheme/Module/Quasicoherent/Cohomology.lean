/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.AffinePushforward
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Affine.Diagonal
public import ReasLib.CategoryTheory.Homology.CohomologicalDeltaFunctor.Effaceable

/-!
# Cohomology of quasicoherent modules

This module records global cohomology on the category of quasicoherent modules, the property of
having vanishing positive-degree global cohomology, and the resulting effaceability and
universality statements.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits
open TopologicalSpace
open Opposite
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.QCoh

/-- The degree-`n` global cohomology functor on quasicoherent modules over a scheme. -/
noncomputable abbrev globalCohomologyFunctor (X : Scheme.{u}) (n : ℕ) :
    QCoh X ⥤ AddCommGrpCat :=
  inclusion X ⋙
    SheafOfModules.toSheaf X.ringCatSheaf ⋙
      Sheaf.cohomologyPresheafFunctor (Opens.grothendieckTopology X.carrier) n ⋙
        (CategoryTheory.evaluation ((Opens X)ᵒᵖ) AddCommGrpCat).obj (op (⊤ : Opens X))

/-- A quasicoherent module is globally cohomologically acyclic when all of its positive-degree
global cohomology objects vanish. -/
def globalCohomologyAcyclic (X : Scheme.{u}) : ObjectProperty (QCoh X) :=
  fun F ↦ ∀ p : ℕ, 0 < p → IsZero ((globalCohomologyFunctor X p).obj F)

variable {X : Scheme.{u}}

end AlgebraicGeometry.Scheme.QCoh

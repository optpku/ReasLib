/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import ReasLib.CategoryTheory.Homology.SpectralSequence.Abutment
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import ReasLib.CategoryTheory.Sites.Cech.Basic
public import ReasLib.CategoryTheory.Sites.Cech.Sheaf
public import ReasLib.CategoryTheory.Sites.Cohomology.Objectwise
import Mathlib.Tactic.CrossRefAttribute

/-!
# Spectral sequences for a Cech covering

This leaf owns the coefficient-natural spectral-sequence interface for one covering family.  The
page-two and abutment targets are named functors, so consumers do not need to unfold a chosen
filtered-complex or a Grothendieck-spectral-sequence realization.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe w z v u

namespace CategoryTheory.Cech

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {U : C} {ι : Type w} [HasFiniteProducts (Over U)]

/-- The abutment target functor, namely site cohomology over the fixed object `U`. -/
@[stacks 03AZ "Cech spectral-sequence abutment target"]
abbrev abutmentFunctor (J : GrothendieckTopology C) (U : C)
    [HasSheafify J AddCommGrpCat.{v}]
    [HasExt.{z} (Sheaf J AddCommGrpCat.{v})] (n : ℕ) :
    Sheaf J AddCommGrpCat.{v} ⥤ AddCommGrpCat.{z} :=
  Sheaf.cohomologyAtObjectFunctor.{z, v, u} J U n

/-- Evaluation of the second page of a coefficient-natural spectral-sequence functor at
bidegree `(p, q)`. -/
@[stacks 03AZ "second-page evaluation functor"]
abbrev pageTwoSource
    (E : Sheaf J AddCommGrpCat.{v} ⥤
      E₂CohomologicalSpectralSequenceNat AddCommGrpCat.{z})
    (p q : ℕ) : Sheaf J AddCommGrpCat.{v} ⥤ AddCommGrpCat.{z} :=
  E ⋙
    SpectralSequence.pageFunctor AddCommGrpCat.{z} _ 2 (2 : ℤ) ⋙
      HomologicalComplex.eval AddCommGrpCat.{z} _ (p, q)

namespace SpectralSequenceSystem

variable {family : ι → Over U}
variable [HasProducts.{w} AddCommGrpCat.{z}]
variable [HasSheafify J AddCommGrpCat.{v}]
variable [HasExt.{z} (Sheaf J AddCommGrpCat.{v})]

end SpectralSequenceSystem

end CategoryTheory.Cech

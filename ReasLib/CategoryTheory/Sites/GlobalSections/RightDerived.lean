/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
public import Mathlib.CategoryTheory.Abelian.Injective.Ext
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import ReasLib.CategoryTheory.Abelian.Injective.RightDerived
public import ReasLib.CategoryTheory.Abelian.Injective.RightDerived.Composition
public import ReasLib.CategoryTheory.Sites.GlobalSections.Hom
public import ReasLib.CategoryTheory.Sites.GlobalSections.Additive

/-! # Sheaf cohomology and right-derived global sections -/

@[expose] public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open HomologicalComplex Opposite ComplexShape CochainComplex.HomComplex

noncomputable section

universe u v

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable [HasSheafify J AddCommGrpCat.{max u v}]
variable [HasGlobalSectionsFunctor J AddCommGrpCat.{max u v}]

variable [HasExt.{max u v} (Sheaf J AddCommGrpCat.{max u v})]

variable [HasInjectiveResolutions (Sheaf J AddCommGrpCat.{max u v})]

end CategoryTheory.Sheaf

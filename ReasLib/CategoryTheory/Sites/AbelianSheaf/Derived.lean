/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import ReasLib.CategoryTheory.Abelian.FunctorialInjectives.Grothendieck

/-!
# Derived categories of abelian sheaves on sites

This file installs the canonical homology and derived-category structures for
abelian sheaves on an arbitrary site.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v z

namespace CategoryTheory.AbelianSheaf

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable [HasSheafify J AddCommGrpCat.{z}]

/-- Abelian sheaves on a site carry the homology structure induced by their abelian category. -/
@[stacks 01DP "abelian-sheaf homology owner"]
instance categoryWithHomology :
    CategoryWithHomology (Sheaf J AddCommGrpCat.{z}) :=
  CategoryTheory.categoryWithHomology_of_abelian

/-- The standard derived-category structure on abelian sheaves over a site. -/
@[stacks 01DP "abelian-sheaf derived-category owner"]
instance hasDerivedCategory :
    HasDerivedCategory (Sheaf J AddCommGrpCat.{z}) :=
  HasDerivedCategory.standard (Sheaf J AddCommGrpCat.{z})

end CategoryTheory.AbelianSheaf

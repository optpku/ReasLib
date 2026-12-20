/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import ReasLib.CategoryTheory.DerivedCategory.BoundedLocalization
public import ReasLib.CategoryTheory.Sites.Cech.Sheaf
public import ReasLib.CategoryTheory.Sites.Derived.Sections
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived Cech-to-site cohomology comparisons

The primary datum is one natural transformation of bounded-below derived-category-valued
coefficient functors.  Its source homology identification is canonical; a degree system fixes the
target identifications in every nonnegative degree at once.  Keeping one derived morphism in the
public bundle prevents unrelated maps in different degrees from being mistaken for one comparison.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe w v u

namespace CategoryTheory.Cech

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {U : C} {ι : Type w} [HasFiniteProducts (Over U)]
variable [HasProducts AddCommGrpCat.{v}]
variable [HasWeakSheafify J AddCommGrpCat.{v}]
variable [HasSheafify J AddCommGrpCat.{v}]
variable
  [(siteAbelianSectionsFunctor J U).mapHomotopyCategoryPlus.comp
      DerivedCategory.Plus.Qh |>.HasRightDerivedFunctor
    (HomotopyCategory.Plus.quasiIso (Sheaf J AddCommGrpCat.{v}))]

/-- Derived sections over `U`, restricted to coefficient sheaves placed in degree zero. -/
@[stacks 03AX "derived site-cohomology target"]
abbrev derivedTarget (J : GrothendieckTopology C) (U : C)
    [HasWeakSheafify J AddCommGrpCat.{v}]
    [HasSheafify J AddCommGrpCat.{v}]
    [Functor.HasRightDerivedFunctor
      ((siteAbelianSectionsFunctor J U).mapHomotopyCategoryPlus ⋙
        DerivedCategory.Plus.Qh)
      (HomotopyCategory.Plus.quasiIso (Sheaf J AddCommGrpCat.{v}))] :
    Sheaf J AddCommGrpCat.{v} ⥤ DerivedCategory.Plus AddCommGrpCat.{v} :=
  sheafToBoundedBelowDerivedSectionsFunctor J U

namespace DerivedComparison

end DerivedComparison

/-- A degree-`p` Cech-to-site comparison is a coefficient-natural morphism from ordinary Cech
cohomology to site cohomology over `U`. -/
@[stacks 03AX "degreewise Cech-to-site comparison"]
abbrev DegreeComparison (J : GrothendieckTopology C) (U : C)
    [HasFiniteProducts (Over U)] {ι : Type w} (family : ι → Over U)
    [HasProducts AddCommGrpCat.{v}]
    [HasWeakSheafify J AddCommGrpCat.{v}]
    [HasSheafify J AddCommGrpCat.{v}]
    [HasExt.{v} (Sheaf J AddCommGrpCat.{v})] (p : ℕ) :=
  cechCohomologyOnSheaves J family p ⟶
    Sheaf.cohomologyPresheafFunctor J p ⋙
      (evaluation Cᵒᵖ AddCommGrpCat.{v}).obj (op U)

namespace DerivedComparison

namespace DegreeSystem

end DegreeSystem

end DerivedComparison

end CategoryTheory.Cech

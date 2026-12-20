/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import ReasLib.CategoryTheory.Sites.Cohomology.Presheaf
import Mathlib.Tactic.CrossRefAttribute

/-!
# Objectwise sheaf cohomology functors

This leaf packages evaluation of the cohomology presheaf functor at a fixed
object of a site, with object and morphism computation API.
-/

@[expose] public section

noncomputable section

universe z w w' v u

namespace CategoryTheory.Sheaf

open CategoryTheory
open Opposite

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- The functor sending an abelian sheaf `F` to its `i`th cohomology object over the fixed site
object `X`. -/
@[stacks 03AY "objectwise cohomology functor"]
noncomputable def cohomologyOverObjectFunctor
    (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{max w v}]
    [HasExt.{z} (Sheaf J AddCommGrpCat.{max w v})]
    (X : C) (i : ℕ) :
    Sheaf J AddCommGrpCat.{max w v} ⥤ AddCommGrpCat.{z} :=
  cohomologyOverPresheafFunctor J (uliftYoneda.{w}.obj X) i

/-- The degree-`i` cohomology functor evaluated at a fixed site object, without a universe lift on
the representable. -/
@[stacks 03AY "cohomology at a fixed object"]
abbrev cohomologyAtObjectFunctor
    (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{v}]
    [HasExt.{w'} (Sheaf J AddCommGrpCat.{v})]
    (X : C) (i : ℕ) :
    Sheaf J AddCommGrpCat.{v} ⥤ AddCommGrpCat.{w'} :=
  cohomologyPresheafFunctor.{w', v, u} J i ⋙
    (evaluation Cᵒᵖ AddCommGrpCat.{w'}).obj (op X)

/-- Objectwise sheaf cohomology with coefficients raised independently of the site universe. -/
@[stacks 03AY "objectwise cohomology with raised coefficients"]
abbrev cohomologyOverObject
    (F : Sheaf J AddCommGrpCat.{max w v})
    [HasSheafify J AddCommGrpCat.{max w v}]
    [HasExt.{z} (Sheaf J AddCommGrpCat.{max w v})]
    (X : C) (i : ℕ) : AddCommGrpCat.{z} :=
  (cohomologyOverObjectFunctor J X i).obj F

end CategoryTheory.Sheaf

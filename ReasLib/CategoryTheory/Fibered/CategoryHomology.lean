/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Presheaf
public import ReasLib.CategoryTheory.Fibered.Presheaf.FiberwiseColimit.Adjunction
public import Mathlib.CategoryTheory.Sites.Sheafification
public import ReasLib.CategoryTheory.Fibered.InheritedPrecoverage.Basic
public import ReasLib.CategoryTheory.Sites.Precoverage.Continuous
public import ReasLib.CategoryTheory.Sites.Precoverage.CoverLifting
public import ReasLib.CategoryTheory.Fibered.InheritedTopology
public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous
public import ReasLib.CategoryTheory.Sites.CategoryHomology.Bar
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Sites.GlobalSections
import Mathlib.Tactic.CrossRefAttribute

/-!
# Bar category homology along fibers

This leaf owns the hypothesis-light bar-complex presheaf and sheaf constructions for a fibered
category.  The projective-resolution presentation is intentionally isolated in
`ReasLib.CategoryTheory.Fibered.CategoryHomology.Derived`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u v wX vX

namespace CategoryTheory.FiberedCategoryOver.FiberHomology.Bar

universe w

variable {C : Type u} [Category.{v} C]
variable (J : GrothendieckTopology C)
variable (X : CategoryTheory.FiberedCategoryOver.{u, v, wX, vX} C)
variable [UnivLE.{max wX vX, w}]

variable [HasWeakSheafify J AddCommGrpCat.{w}]

variable [HasWeakSheafify (X.p.inheritedTopology J) AddCommGrpCat.{w}]

/-- Restriction of the sheafification unit to one fiber. -/
@[stacks 08PI "bar fiber restriction to the associated sheaf"]
abbrev restrictionToAssociated
    (F : X.totalᵒᵖ ⥤ AddCommGrpCat.{w}) (V : C) :
    Presheaf.restrict X AddCommGrpCat.{w} F V ⟶
      Presheaf.restrict X AddCommGrpCat.{w}
        ((presheafToSheaf (X.p.inheritedTopology J) AddCommGrpCat.{w}).obj F).1 V :=
  Functor.whiskerLeft
    ((Functor.Fiber.fiberInclusion : X.p.Fiber V ⥤ X.total).op)
    (toSheafify (X.p.inheritedTopology J) F)

end CategoryTheory.FiberedCategoryOver.FiberHomology.Bar

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.CofilteredSystem
import Mathlib.Tactic.CrossRefAttribute

/-!
# Additive and Module-Valued Eventual Ranges

This leaf refines mathlib's set-valued `Functor.eventualRange` with the
additive-subgroup and submodule structures needed for inverse systems in
algebra and sheaf cohomology.  The underlying stabilization predicate remains
mathlib's `Functor.IsMittagLeffler`.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace CategoryTheory.Functor

variable {D : Type*} [Category D]

/-- The eventual range of an additive inverse system, equipped with its
canonical additive-subgroup structure. -/
@[stacks 0595 "additive eventual range"]
def eventualRangeAddSubgroup (F : D ⥤ AddCommGrpCat) (j : D) : AddSubgroup (F.obj j) :=
  ⨅ (i : D) (f : i ⟶ j), (F.map f).hom.range

variable {J : Type u} [Category J]
variable {R : Type v} [Ring R]

/-- The stable image at `i` of a module-valued inverse system is the
intersection of the ranges of all maps into `i`. -/
@[stacks 0595 "module-valued stable image"]
def stableImage (A : J ⥤ ModuleCat R) (i : J) : Submodule R (A.obj i) :=
  ⨅ (j : J) (_f : j ⟶ i), LinearMap.range (A.map _f).hom

end CategoryTheory.Functor

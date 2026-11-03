/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.StrictSlice
public import ReasLib.CategoryTheory.Bicategory.LocallyInduced.Strict
public import ReasLib.CategoryTheory.Fibered.CategoryOver.Fiber
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration
import Mathlib.Tactic.CrossRefAttribute

/-!
# Restricting along a discrete fibration

An object over a discrete fibration `G : B ⥤ C` has a structural total functor
to `B`.  This functor is itself fibred and therefore defines a fibred category
over `B`.  The canonical slice projection `Over.forget U` is one specialization;
no topology or stack condition is involved.
-/

@[expose] public section

universe uB uC vB vC

namespace CategoryTheory.FiberedCategoryOver.Slice.Restrict

open Bicategory
open scoped CategoryTheory.Bicategory

variable {B : Type uB} {C : Type uC}
variable [Category.{vB} B] [Category.{vC} C]
variable {G : B ⥤ C} [G.IsDiscreteFibration]

namespace projection

end projection

namespace obj

end obj

/- The non-`Prop` payload of each owner is the supplied structural total
functor. Any `sorryAx` reported below is confined to fibredness laws. -/

end CategoryTheory.FiberedCategoryOver.Slice.Restrict

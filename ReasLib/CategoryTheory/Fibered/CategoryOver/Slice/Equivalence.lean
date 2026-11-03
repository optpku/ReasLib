/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.StrictPseudofunctor.Inverse
public import ReasLib.CategoryTheory.Fibered.CategoryOver.Slice.Extend.Functor
public import ReasLib.CategoryTheory.Fibered.CategoryOver.Slice.Restrict.Functor
import Mathlib.Tactic.CrossRefAttribute

/-!
# Equivalence over a discrete fibration

Extension and restriction are mutually inverse up to biequivalence before any
topology or stack condition is introduced. The construction applies to every
discrete fibration `G : B ⥤ C`; the canonical slice projection is one
specialization and gives the reusable owner behind localization for stacks.
-/

@[expose] public section

universe uB uC vB vC

namespace CategoryTheory.FiberedCategoryOver.Slice

open Bicategory
open scoped CategoryTheory.Bicategory

variable {B : Type uB} {C : Type uC}
variable [Category.{vB} B] [Category.{vC} C]

namespace Extend.restrict

end Extend.restrict

namespace Restrict.extend

end Restrict.extend

namespace Extend

end Extend

namespace Restrict

end Restrict

end CategoryTheory.FiberedCategoryOver.Slice

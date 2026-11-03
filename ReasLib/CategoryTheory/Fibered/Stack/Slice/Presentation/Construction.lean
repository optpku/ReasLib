/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.Slice.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Maps between the two strict-slice presentations

The internal strict slice in `StackOver J` and the full subbicategory of the neutral strict
slice carry the same data.  This file owns the two repackaging strict pseudofunctors and the
source-facing constructor and projections for the neutral presentation.
-/

@[expose] public section

universe u v

namespace CategoryTheory

open Bicategory ObjectProperty
open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace StackOver.Localization

variable {J : GrothendieckTopology C}

namespace StackSlice

end StackSlice

namespace OverSlice

end OverSlice

end StackOver.Localization

end CategoryTheory

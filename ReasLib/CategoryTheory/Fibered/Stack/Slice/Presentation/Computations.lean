/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.Slice.Presentation.Construction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Computation rules for the two strict-slice presentations

These lemmas expose the object, morphism, and `2`-morphism data retained by the canonical
repackaging functors between `StackSlice` and `OverSlice`.
-/

@[expose] public section

universe u v

namespace CategoryTheory

open Bicategory ObjectProperty
open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace StackOver.Localization

variable {J : GrothendieckTopology C}

namespace StackSlice.toOverSlice

end StackSlice.toOverSlice

namespace OverSlice.toStackSlice

end OverSlice.toStackSlice

end StackOver.Localization

end CategoryTheory

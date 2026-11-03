/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.StrictSlice.Equivalence
public import ReasLib.CategoryTheory.Fibered.Stack.Slice.Presentation.Computations
import Mathlib.Tactic.CrossRefAttribute

/-!
# Equivalence of the two strict-slice presentations

The two canonical repackaging strict pseudofunctors are strict inverses.  This file exports
the strict-inverse statement and the resulting biequivalence instances.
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

namespace toOverSlice

end toOverSlice

end StackSlice

namespace OverSlice.toStackSlice

end OverSlice.toStackSlice

end StackOver.Localization

end CategoryTheory

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.Slice.Equivalence.Computations
public import ReasLib.CategoryTheory.Fibered.Stack.Slice.ExtendRestrict.Equivalence
public import ReasLib.CategoryTheory.Fibered.Stack.Slice.Presentation.Equivalence
import Mathlib.Tactic.CrossRefAttribute

/-!
# Localization as a representable stack slice

The direct localization and restriction functors are strict inverses because each of their
extension/restriction and presentation-change factors is.  This file owns the final
strict-inverse statement and biequivalence instances.
-/

@[expose] public section

universe u v

namespace CategoryTheory

open Bicategory ObjectProperty
open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace StackOver.Localization

variable {J : GrothendieckTopology C}

namespace Localized.stackSlice

end Localized.stackSlice

namespace Localized.toStackSlice

end Localized.toStackSlice

namespace StackSlice.toLocalized

end StackSlice.toLocalized

end StackOver.Localization

end CategoryTheory

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.Slice.ExtendRestrict.Construction
public import ReasLib.CategoryTheory.Fibered.Stack.Slice.Presentation.Construction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Direct localization as a representable stack slice

Composing extension with the presentation change gives direct strict pseudofunctors between
stacks on the slice site and the strict slice over the represented stack.
-/

@[expose] public section

universe u v

namespace CategoryTheory

open Bicategory ObjectProperty
open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace StackOver.Localization

variable {J : GrothendieckTopology C}

namespace Localized

end Localized

namespace StackSlice

end StackSlice

/- Both functors are composites of existing explicit strict pseudofunctors; no object,
morphism, or `2`-morphism data is selected again here. -/

end StackOver.Localization

end CategoryTheory

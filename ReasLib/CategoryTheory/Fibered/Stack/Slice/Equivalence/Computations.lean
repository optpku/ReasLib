/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.Slice.Equivalence.Construction
public import ReasLib.CategoryTheory.Fibered.Stack.Slice.Presentation.Computations
import Mathlib.Tactic.CrossRefAttribute

/-!
# Computation rules for direct localization

These lemmas expose direct localization and restriction on objects, `1`-morphisms, and
`2`-morphisms, together with the source-facing domain and structural-map projections.
-/

@[expose] public section

universe u v

namespace CategoryTheory

open Bicategory ObjectProperty
open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace StackOver.Localization

variable {J : GrothendieckTopology C}

namespace Localized.toStackSlice

end Localized.toStackSlice

namespace StackSlice.toLocalized

end StackSlice.toLocalized

end StackOver.Localization

end CategoryTheory

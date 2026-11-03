/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.StrictSlice.Construction
public import ReasLib.CategoryTheory.Fibered.Representable.Stack
public import ReasLib.CategoryTheory.Fibered.Stack.InheritedTopology.Over
import Mathlib.Tactic.CrossRefAttribute

/-!
# Basic presentations of stacks over a slice

This file owns the three bicategories used in localization over a representable object:
stacks on the slice site, the corresponding full subbicategory of a neutral strict slice,
and the strict slice internal to stacks.  It also exposes the projections from the neutral
presentation that do not depend on a sheaf witness for the representing object.
-/

@[expose] public section

universe u v

namespace CategoryTheory

open Bicategory ObjectProperty
open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace StackOver.Localization

variable {J : GrothendieckTopology C}

namespace OverSlice

end OverSlice

/- The three carriers are canonical owners.  `OverSlice.stack` only re-bundles the domain
and its existing stack witness; it does not choose any mathematical data. -/

end StackOver.Localization

end CategoryTheory

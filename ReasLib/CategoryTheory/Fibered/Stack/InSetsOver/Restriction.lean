/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Restriction
public import ReasLib.CategoryTheory.Fibered.Stack.InSetsOver
import Mathlib.Tactic.CrossRefAttribute

/-!
# The ordinary full-subbicategory presentation of stacks in sets

A stack in sets can be viewed either through the established nested stack hierarchy or directly
as a category fibred in sets satisfying the stack condition.  This file gives the explicit
equivalence between those presentations.  It is the target-side bridge used when an ambient
ordinary category equivalence is restricted by an object property.
-/

@[expose] public section

universe u v w uS vS

namespace CategoryTheory

open Bicategory ObjectProperty
open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace IsStack.OnSite.Sets

end IsStack.OnSite.Sets

namespace StackOver.Sets.Restrict

variable {J : GrothendieckTopology C}

end StackOver.Sets.Restrict

end CategoryTheory

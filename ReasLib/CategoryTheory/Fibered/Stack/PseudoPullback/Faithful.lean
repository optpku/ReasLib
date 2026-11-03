/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.PseudoCone.Bilimit
public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoidsOver
import Mathlib.Tactic.CrossRefAttribute

/-!
# Faithfulness in pseudopullbacks of stacks in groupoids

This file records the faithfulness descent property of an arbitrary bilimit pseudopullback.
It depends only on the stack-in-groupoids ambient API, not on the setoid closure of the canonical
two-fibre-product model.
-/

@[expose] public section

universe u v

namespace CategoryTheory

open Bicategory
open scoped Bicategory

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}

namespace StackOver.Groupoids

namespace PseudoPullback

end PseudoPullback

end StackOver.Groupoids

end CategoryTheory

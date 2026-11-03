/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.TwoFibreProduct.Basic
public import ReasLib.CategoryTheory.Fibered.Stack.InSetoids
public import ReasLib.CategoryTheory.Fibered.Setoids.PseudoPullback
import Mathlib.Tactic.CrossRefAttribute

/-!
# Thin fibers of two-fibre products of stacks

This file specializes the neutral mixed setoid-closure API for based pseudo-pullbacks to the
canonical two-fibre product of stacks. The apex and its universal property remain owned by
`TwoFibreProduct.Basic`; stack descent is the only property added at this layer.
-/

@[expose] public section

universe u v

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}

namespace StackOver.Groupoids

namespace TwoFibreProduct

end TwoFibreProduct

end StackOver.Groupoids

end CategoryTheory

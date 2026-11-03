/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Pseudofunctor
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Bundled.Map
public import ReasLib.CategoryTheory.Fibered.CategoryOver.TwoFibreProduct.Pseudofunctor
public import ReasLib.CategoryTheory.Fibered.Stack.Over.Projection
public import ReasLib.CategoryTheory.Fibered.Stack.Over.TwoFibreProduct
import Mathlib.Tactic.CrossRefAttribute

/-!
# Two-fibre products as a pseudofunctor on stacks

The construction first forgets the stack condition componentwise from a bundled cospan and then
applies the neutral two-fibre-product pseudofunctor on fibred categories.  The result is lifted
back to stacks using the stack-closure theorem for its object action.
-/

@[expose] public section

noncomputable section

universe u v w vB

namespace CategoryTheory

open Bicategory ObjectProperty
open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace StackOver.TwoFibreProduct

variable (J : GrothendieckTopology C)

end StackOver.TwoFibreProduct

end CategoryTheory

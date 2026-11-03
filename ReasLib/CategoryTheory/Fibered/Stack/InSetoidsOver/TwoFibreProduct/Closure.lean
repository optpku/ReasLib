/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.InSetoidsOver.Basic
public import ReasLib.CategoryTheory.Fibered.Stack.InSetoidsOver.Hom.Construction
public import ReasLib.CategoryTheory.Fibered.Stack.TwoFibreProduct.Basic
public import ReasLib.CategoryTheory.Fibered.Stack.TwoFibreProduct.Thin
import Mathlib.Tactic.CrossRefAttribute

/-!
# Setoid-source closure for two-fibre products

This leaf records the thin-fiber conclusion for a groupoid-valued two-fibre product whose two
sources are stacks in setoids. It is independent of the setoid-valued bilimit packaging.
-/

@[expose] public section

universe u v w vB

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}

namespace StackOver.Groupoids.TwoFibreProduct

end StackOver.Groupoids.TwoFibreProduct

end CategoryTheory

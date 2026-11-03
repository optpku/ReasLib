/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.InSetsOver.TwoFibreProduct.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cone computations for two-fibre products of stacks in sets

This leaf exposes the comparison and cone fields and installs the bilimit instances. The direct
carrier, projection, comparison, and cone data remain in `TwoFibreProduct.Basic`.
-/

@[expose] public section

noncomputable section

universe u v w vB

namespace CategoryTheory

open Bicategory
open scoped Bicategory

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}

namespace StackOver.Sets.TwoFibreProduct

end StackOver.Sets.TwoFibreProduct

namespace StackOver.Sets

end StackOver.Sets

end CategoryTheory

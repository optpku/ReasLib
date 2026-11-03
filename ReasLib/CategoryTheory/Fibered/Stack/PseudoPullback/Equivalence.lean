/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.ProjectionEquivalence
public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoidsOver.Equivalence
public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoidsOver.Local
public import ReasLib.CategoryTheory.Fibered.Stack.InSetoids
import Mathlib.Tactic.CrossRefAttribute

/-!
# Equivalences in pseudopullbacks of stacks in groupoids

Equivalence of one cospan leg in a bilimit pseudopullback is detected by the opposite
projection. The stack-in-setoids closure is exposed first for an equivalence hypothesis, then
through a source-facing fully-faithful and locally-essentially-surjective criterion.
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

namespace IsEquivalence

end IsEquivalence

namespace rightInSetoids

end rightInSetoids

namespace leftInSetoids

end leftInSetoids

end PseudoPullback

end StackOver.Groupoids

end CategoryTheory

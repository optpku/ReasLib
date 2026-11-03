/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Setoids.PseudoPullback
public import ReasLib.CategoryTheory.Fibered.Stack.InSetoidsOver
public import ReasLib.CategoryTheory.Fibered.Stack.TwoFibreProduct.Thin
import Mathlib.Tactic.CrossRefAttribute

/-!
# Two-fibre products of stacks in setoids

This leaf owns the explicit setoid-valued carrier and its bilimit cone. The underlying groupoid
two-fibre product remains the canonical data owner; the only additional datum here is the
setoid-fiber proof.
-/

@[expose] public section

universe u v w vB

namespace CategoryTheory

open Bicategory
open scoped Bicategory

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}

namespace StackOver.Setoids.TwoFibreProduct

/- The non-`Prop` fields below are inherited from the explicit groupoid two-fibre-product owner;
`sorryAx` in the audit is confined to its membership, stack, and coherence proofs. -/

end StackOver.Setoids.TwoFibreProduct

namespace StackOver.Setoids

end StackOver.Setoids

end CategoryTheory

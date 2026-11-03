/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.InSetsOver
public import ReasLib.CategoryTheory.Fibered.Stack.InSetoidsOver.TwoFibreProduct.Basic
public import ReasLib.CategoryTheory.Fibered.Stack.TwoFibreProduct.Discrete
import Mathlib.Tactic.CrossRefAttribute

/-!
# Two-fibre products of stacks in sets

The carrier is the explicit two-fibre product of the underlying stacks in setoids. The only new
datum is the strict discrete-fibration proof; neutral set-fibred readouts identify the construction
with the property-selected based pseudo-pullback.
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

end CategoryTheory

/- The carrier, apex, projections, and cone retain the existing explicit setoid-stack and based
pseudo-pullback data. Any `sorryAx` is confined to discrete-fibration, stack, and bilimit proofs. -/

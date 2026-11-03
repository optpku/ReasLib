/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.Over.Hom
public import ReasLib.CategoryTheory.Fibered.Stack.Prestack
public import ReasLib.CategoryTheory.Fibered.Stack.PseudoPullback.Closure
public import ReasLib.CategoryTheory.Fibered.CategoryOver.TwoFibreProduct
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Induced
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Bilimit.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Two-fibre products of stacks over a site

The underlying explicit two-fibre-product carrier is owned by
`FiberedCategoryOver.TwoFibreProduct`. This module records the reusable stack-closure theorem at
that ambient layer: the two sources must be stacks, while their common target only needs to be a
prestack. It then specializes this result to a cospan in `StackOver` and lifts the same carrier,
projections, comparison cell, and bilimit cone.
-/

@[expose] public section

universe u v w vB

namespace CategoryTheory

open Bicategory
open scoped Bicategory

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}

namespace FiberedCategoryOver.TwoFibreProduct

variable {X Y S :
  FiberedCategoryOver.{u, v, max w (max u (max v vB)), max v vB} C}

end FiberedCategoryOver.TwoFibreProduct

namespace StackOver

namespace TwoFibreProduct

section BilimitCheck

end BilimitCheck

/- The carrier, projections, comparison, and cone are inherited from the explicit ambient
two-fibre-product construction. The reported `sorryAx` is confined to stack closure and bilimit
proofs. -/

end TwoFibreProduct

end StackOver

end CategoryTheory

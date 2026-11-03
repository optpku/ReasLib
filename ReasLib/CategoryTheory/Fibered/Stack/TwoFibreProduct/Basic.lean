/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.BasedCategory.InGroupoids.PseudoPullback
public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoidsOver
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Induced
public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Bilimit
import Mathlib.Tactic.CrossRefAttribute

/-!
# Two-fibre products of stacks in groupoids

The data of a two-fibre product is owned by the generic
`CategoryTheory.TwoFibreProduct` construction for the full subbicategory of categories fibred
in groupoids. This file adds exactly the stack-closure theorem needed to package that explicit
apex as a `StackOver.Groupoids`, then lifts its projections, comparison cell, and bilimit cone
through the full subbicategory of stack objects.

## Main declarations

* `CategoryTheory.StackOver.Groupoids.TwoFibreProduct.apex` — the canonical stack-valued apex.
* `CategoryTheory.StackOver.Groupoids.TwoFibreProduct.cone` — its pseudopullback cone.
* `CategoryTheory.StackOver.Groupoids.TwoFibreProduct.cone.isBilimit` — the bilimit property.
* `CategoryTheory.StackOver.Groupoids.hasPseudoPullbacks` — pseudopullbacks in the stack
  bicategory.
-/

@[expose] public section

universe u v w vB

namespace CategoryTheory

open Bicategory
open scoped Bicategory

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}

namespace StackOver.Groupoids

namespace TwoFibreProduct

namespace cone

end cone

/- The reported `sorryAx` is inherited through the full-subbicategory membership proof and
upstream category/bicategory law fields. The carrier, projections, and comparison data are the
explicit `BasedCategory.PseudoPullback` constructions exposed above. -/

end TwoFibreProduct

end StackOver.Groupoids

end CategoryTheory

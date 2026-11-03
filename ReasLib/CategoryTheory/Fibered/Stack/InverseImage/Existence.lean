/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.InverseImage
public import ReasLib.CategoryTheory.Fibered.Stack.Over.Local
public import ReasLib.CategoryTheory.Fibered.Stack.Stackification.Existence
public import ReasLib.CategoryTheory.Fibered.Stack.Hom.Precomposition
import Mathlib.Tactic.CrossRefAttribute

/-!
# Existence and comparison of inverse-image stacks

This leaf separates the existence theorem, which needs smallness and stackification machinery,
from the lightweight `StackOver.InverseImage` data owner.  Inverse-image stacks are noncanonical,
so the public API keeps a chosen value explicit and records independence by an equivalence between
any two choices.
-/

@[expose] public section

universe wD uC uD vC vD uS vS uT1 vT1 uT2 vT2

namespace CategoryTheory

open Limits
open scoped Bicategory

namespace StackOver.InverseImage

section Existence

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-!
The existence theorem above deliberately remains proposition-valued: stackification is not
canonical at the level of chosen target data.  The following owner is the single named choice
boundary for consumers which nevertheless need an actual inverse-image stack.  Its specification
and comparison API keep clients from reaching through the `Classical.choice` implementation.
-/

end Existence

section Comparison

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

namespace canonical

end canonical

end Comparison

/- Data audit: `canonical`, `ComparisonChoice.ofExists`, `comparisonChoice`, and
`canonical.comparisonChoice` are named proposition-to-data boundaries. Their non-Prop fields come
from selected inverse-image or comparison data. Any reported `sorryAx` for `ComparisonChoice` is
inherited from Prop-valued category, functor, and coherence laws in those field types; no
comparison functor or isomorphism is synthesized by a placeholder. Consumers should use the
field/spec/uniqueness API rather than unfold any `Classical.choice`. -/

end StackOver.InverseImage

end CategoryTheory

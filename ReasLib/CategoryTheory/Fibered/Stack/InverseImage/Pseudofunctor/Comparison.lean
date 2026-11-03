/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.InverseImage.Pseudofunctor.Computations
public import ReasLib.CategoryTheory.Fibered.Stack.InverseImage.Comparison.MapHom.Components
import Mathlib.Tactic.CrossRefAttribute

/-!
# Stackification comparison for the inverse-image pseudofunctor

The selected inverse-image map becomes the pushed-forward source map after postcomposition with
the target stackification comparison.  This file exposes that natural isomorphism directly at the
global-choice and pseudofunctor layers.
-/

@[expose] public section

universe uC uD vC vD w₀ w₁

namespace CategoryTheory

open Bicategory Limits
open scoped Bicategory

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

namespace StackOver.InverseImage

variable {u : C ⥤ D}
variable [HasPullbacks C] [HasEqualizers C]
variable [PreservesLimitsOfShape WalkingCospan u]
variable [PreservesLimitsOfShape WalkingParallelPair u]

end StackOver.InverseImage

end CategoryTheory

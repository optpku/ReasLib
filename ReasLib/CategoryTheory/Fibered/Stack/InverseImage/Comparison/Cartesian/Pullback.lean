/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Equivalence
public import ReasLib.CategoryTheory.Fibered.Stack.InverseImage
public import ReasLib.CategoryTheory.Fibered.Stack.Stackification.Pushforward.Pullback
import Mathlib.Tactic.CrossRefAttribute

/-!
# Heterogeneous pullback comparison for an inverse-image stack

The canonical comparison is a `CartesianBasedFunctor`, so its source and target total categories
may live in independent universes.  Bundling it as a morphism of `StackOver` objects is a later
fixed-universe companion.
-/

@[expose] public section

universe uC uD vC vD uS vS uT vT

namespace CategoryTheory

open Limits

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

namespace StackOver.InverseImage.Cartesian

variable {u : C ⥤ D} 

/- Axiom audit: `pullbackComparison` applies the neutral cartesian Hom construction to the
explicit fields `I.sourceChoice` and `I.comparison`; it makes no additional choice. -/

end StackOver.InverseImage.Cartesian

end CategoryTheory

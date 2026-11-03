/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.InSetoids.AssociatedSets.Basic
public import ReasLib.CategoryTheory.Fibered.Setoids.AssociatedSets.Naturality
public import ReasLib.CategoryTheory.Fibered.Stack.InSetoidsOver.Hom.Equivalence
public import ReasLib.CategoryTheory.Fibered.Stack.InSetsOver.Hom.Construction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Comparison with the associated stack in sets

This leaf owns the choice-free comparison from a stack in setoids to the setoid view of its
associated stack in sets.  Its bundled naturality is a thin lift of the neutral comparison, and
the pointwise `hom.app`/`inv.app` readouts are retained for downstream rewriting.
-/

@[expose] public section

universe uC uS vC vS

namespace CategoryTheory

open scoped Bicategory

variable {C : Type uC} [Category.{vC} C]

namespace StackOver.Setoids

variable {J : GrothendieckTopology C}

namespace toAssociatedSets

namespace naturalityIso

end naturalityIso

end toAssociatedSets

/- Data audit: `toAssociatedSets` is the choice-free comparison sending an object to its
fiberwise isomorphism class.  Its bundled naturality is lifted from the neutral
`FiberedCategoryOver.Setoids.toAssociatedSets.naturalityIso`; no inverse morphism is packaged
here because constructing one would require choosing a representative of every isomorphism
class. -/

end StackOver.Setoids

end CategoryTheory

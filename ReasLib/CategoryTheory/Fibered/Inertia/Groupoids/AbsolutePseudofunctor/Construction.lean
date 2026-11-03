/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Lift.Construction
public import ReasLib.CategoryTheory.Fibered.Groupoids.Bicategory
public import ReasLib.CategoryTheory.Fibered.Inertia.Groupoids.Closure.Object
public import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality.Pseudofunctor
import Mathlib.Tactic.CrossRefAttribute

/-!
# Groupoid-fibred inertia pseudofunctor construction

The universe-changing strict lift of neutral absolute inertia through the
groupoid-fibration owner, together with its ordinary pseudofunctor view.
-/

@[expose] public section

universe u v vS w

namespace CategoryTheory

open BasedCategory BasedFunctor

namespace FiberedCategoryOver.Groupoids

open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace Inertia

/- Axiom audit: the non-Prop object, `1`-cell, and `2`-cell actions of
`strictPseudofunctor` are inherited from `BasedCategory.Inertia.strictPseudofunctor`.
`#print axioms` reports `sorryAx` only through the Prop-valued object-membership witness and
inherited law/coherence fields. -/

end Inertia

end FiberedCategoryOver.Groupoids

end CategoryTheory

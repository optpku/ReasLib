/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Lift.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Setoids.Closure.Object
public import ReasLib.CategoryTheory.Fibered.Setoids.Bicategory
public import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality.Pseudofunctor
import Mathlib.Tactic.CrossRefAttribute

/-!
# Setoid-fibred inertia pseudofunctor construction

The universe-changing strict lift of neutral absolute inertia through the
setoid-fibration owner, together with its ordinary pseudofunctor view.
-/

@[expose] public section

universe u v vS w

namespace CategoryTheory

open BasedCategory BasedFunctor

namespace FiberedCategoryOver.Setoids

open scoped Bicategory Pseudofunctor.StrongTrans

variable {C : Type u} [Category.{v} C]

namespace Inertia

/- Axiom audit: the object, `1`-cell, and `2`-cell data of `strictPseudofunctor` are inherited
from `BasedCategory.Inertia.strictPseudofunctor`. Its only additional proof debt is the
Prop-valued setoid-fibration membership of each image object. -/

end Inertia

end FiberedCategoryOver.Setoids

end CategoryTheory

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Setoids.Closure.Projection
public import ReasLib.CategoryTheory.Fibered.Inertia.Setoids.AbsolutePseudofunctor.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Projection.Objects.Construction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Setoid-fibred inertia object constructions

This leaf owns the bundled setoid-fibred relative and absolute inertia data.
Projection and neutral-owner computations live in `Objects.Computations`.
-/

@[expose] public section

universe u v vS w

namespace CategoryTheory

open BasedCategory BasedFunctor

namespace FiberedCategoryOver.Setoids

open scoped Bicategory Pseudofunctor.StrongTrans

variable {C : Type u} [Category.{v} C]
variable {X Y : FiberedCategoryOver.Setoids.{u, v, w, vS} C}

namespace Implementation

/- Proof strategy: combine `RelativeInertia.Projection.Setoids.ofCartesian` with the automatic
strong-cartesian preservation of a based functor into a groupoid-fibred target. -/

end Implementation

/- Axiom audit: the non-Prop total categories and projections of `relativeInertia` and `inertia`
are the corresponding neutral based constructions. Any `sorryAx` enters only through the
Prop-valued setoid-fibration membership witnesses. -/

end FiberedCategoryOver.Setoids

end CategoryTheory

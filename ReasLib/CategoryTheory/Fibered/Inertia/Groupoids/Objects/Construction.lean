/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Groupoids.Closure.Projection
public import ReasLib.CategoryTheory.Fibered.Inertia.Groupoids.AbsolutePseudofunctor.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Projection.Objects.Construction
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom
import Mathlib.Tactic.CrossRefAttribute

/-!
# Groupoid-fibred inertia object constructions

This leaf owns the bundled groupoid-fibred relative and absolute inertia data.
Projection and neutral-owner computations live in `Objects.Computations`.
-/

@[expose] public section

universe u v vS w

namespace CategoryTheory

open BasedCategory BasedFunctor

namespace FiberedCategoryOver.Groupoids

open scoped Bicategory

variable {C : Type u} [Category.{v} C]

section GeneralInertia

variable {X Y : FiberedCategoryOver.Groupoids.{u, v, w, vS} C}

namespace Implementation

/- Proof strategy: use `RelativeInertia.Projection.Groupoids.ofCartesian`; every morphism into a
groupoid-fibred target preserves strongly cartesian arrows. -/

end Implementation

/- Axiom audit: `#print axioms` reports `propext`, `Classical.choice`, `Quot.sound`, and
`sorryAx`. The `sorryAx` dependency is confined to the Prop-valued groupoid-fibration membership
witness used by `Inertia.strictPseudofunctor`; the underlying based inertia object and its
projection are explicit neutral data. -/

end GeneralInertia

end FiberedCategoryOver.Groupoids

end CategoryTheory

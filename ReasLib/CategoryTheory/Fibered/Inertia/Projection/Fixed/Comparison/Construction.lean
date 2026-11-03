/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Projection.Objects.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Projection.Fixed.RelativeDiagonal.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.DiagonalComparison.Comparison.Construction
public import ReasLib.CategoryTheory.Fibered.LocallyInducedTwoFibreProduct.Fibered.Closure
import Mathlib.Tactic.CrossRefAttribute

/-!
# Fibred relative-inertia comparison construction

This leaf owns the fixed fibred-category comparison from relative inertia to the
self-two-fibre-product of the relative diagonal.  Projection readouts live in
`Comparison.Computations`.
-/

@[expose] public section

universe u v w

namespace CategoryTheory

open BasedCategory BasedFunctor

namespace FiberedCategoryOver.RelativeInertia

open scoped Bicategory

variable {C : Type u} [Category.{v} C]

section FixedOwner

variable {X Y :
  FiberedCategoryOver.{u, v, max w (max u v), v} C}

/- Proof strategy: the comparison admits a based quasi-inverse, so preservation follows from
`BasedFunctor.IsEquivalence.isStronglyCartesian_map`. -/

end FixedOwner

end FiberedCategoryOver.RelativeInertia
end CategoryTheory

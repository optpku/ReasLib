/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Groupoids.Objects.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Groupoids.FixedPseudoPullback.RelativeDiagonal.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.DiagonalComparison.Comparison.Construction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Fixed groupoid-fibred relative-inertia comparison construction

The owner-level forward comparison from relative inertia to the self
two-fibre-product of the fixed relative diagonal.
-/

@[expose] public section

universe u v w

namespace CategoryTheory

open BasedCategory BasedFunctor

namespace FiberedCategoryOver.Groupoids.RelativeInertia

open scoped Bicategory

variable {C : Type u} [Category.{v} C]

section FixedPseudoPullbackOwner

variable {X Y :
  FiberedCategoryOver.Groupoids.{u, v, max w (max u v), v} C}

end FixedPseudoPullbackOwner

end FiberedCategoryOver.Groupoids.RelativeInertia

end CategoryTheory

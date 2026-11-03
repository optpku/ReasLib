/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Projection.Fixed.Comparison.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.DiagonalComparison.Inverse.Construction
public import ReasLib.CategoryTheory.Fibered.LocallyInducedTwoFibreProduct.Fibered.Closure
import Mathlib.Tactic.CrossRefAttribute

/-!
# Fibred relative-inertia comparison inverse construction

This leaf owns the explicit inverse of the fixed fibred-category relative-inertia comparison.
Readout computations live in `Inverse.Computations`.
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

/- Proof strategy: the explicit inverse belongs to
`BasedFunctor.RelativeInertia.diagonalComparison.quasiInverse`; apply preservation of strongly cartesian
morphisms by a based equivalence. -/

end FixedOwner

end FiberedCategoryOver.RelativeInertia
end CategoryTheory

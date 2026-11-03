/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.DiagonalComparison.Comparison.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.DiagonalComparison.Unit.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.DiagonalComparison.Counit.Construction
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Equivalence.Basic
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Relative inertia comparison equivalence construction

This module owns the explicit quasi-inverse and the equivalence instances for the
relative-inertia diagonal comparison. Component readouts live in `Computations`.
-/

open CategoryTheory
open CategoryTheory.Limits
open BasedCategory
open BasedFunctor
open scoped Bicategory

universe uC vC

namespace CategoryTheory

variable {C : Type uC} [Category.{vC} C]

namespace BasedFunctor

variable {X Y : BasedCategory C}

/- Proof strategy: apply `BasedFunctor.QuasiInverse.isEquivalence` to
`RelativeInertia.diagonalComparison.quasiInverse F`. -/

/- Proof strategy: reverse `RelativeInertia.diagonalComparison.quasiInverse F` with
`BasedFunctor.QuasiInverse.symm`, then use `BasedFunctor.QuasiInverse.isEquivalence`. -/

end BasedFunctor

end CategoryTheory

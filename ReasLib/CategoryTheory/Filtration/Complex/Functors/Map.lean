/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.Functors
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Computation for filtered-complex functors

This leaf exposes the additive computations of the standard underlying, stage, associated-graded,
and graded-piece maps.  The functors themselves remain owned by `Complex/Functors` and the
category-independent constructions by `Filtration/Functors`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CategoryTheory.FilteredComplex

variable {A : Type u} [Category.{v} A] [Preadditive A]
variable {K L : FilteredComplex A}

variable [HasCokernels A]

end CategoryTheory.FilteredComplex

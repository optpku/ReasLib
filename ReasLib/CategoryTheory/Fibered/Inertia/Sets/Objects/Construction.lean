/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Sets.AbsolutePseudofunctor.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Projection.Objects.Construction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Set-fibred inertia object constructions

This leaf owns the bundled relative and absolute inertia data in the strict
discrete-fibration owner. Projection and neutral-owner computations live in
`Objects.Computations`.
-/

@[expose] public section

universe u v vS w

namespace CategoryTheory

open BasedCategory BasedFunctor
open scoped Bicategory

namespace FiberedCategoryOver.Sets

variable {C : Type u} [Category.{v} C]
variable {X Y : FiberedCategoryOver.Sets.{u, v, w, vS} C}

namespace Implementation

end Implementation

end FiberedCategoryOver.Sets

end CategoryTheory

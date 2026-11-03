/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Substack
public import ReasLib.AlgebraicGeometry.GroupoidsOver.FirstOrderThickening

/-!
# First-order thickenings of algebraic stacks

First-order substacks are replete full subcategories whose canonical inclusions
are closed immersions and first-order thickenings of groupoid fibrations.
The map-level presentation property also records full faithfulness.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

namespace IsFirstOrderThickening

end IsFirstOrderThickening

end AlgebraicGeometry.AlgebraicStack

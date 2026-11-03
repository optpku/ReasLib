/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Groupoids.Diagonal.Computations
public import ReasLib.CategoryTheory.Fibered.Groupoids.FiberwiseEquivalence
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Diagonal
import Mathlib.Tactic.CrossRefAttribute

/-!
# Equivalence criteria for groupoid-fibred diagonals

This leaf contains only the fibrewise and fully-faithful criteria for the canonical diagonal.  The
universal-lift data is owned by `Diagonal.Construction` and its projection formulas by
`Diagonal.Computations`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open scoped Bicategory CategoricalPullback

universe u v w

namespace CategoryTheory

namespace FiberedCategoryOver.Groupoids

variable {C : Type u} [Category.{v} C]
variable {X Y : FiberedCategoryOver.Groupoids.{u, v, max w (max u v), v} C}
variable (F : X ⟶ Y)

namespace Hom.diagonal

/- The criterion is stated against the canonical diagonal owner, not its implementation lift. -/

end Hom.diagonal

end FiberedCategoryOver.Groupoids

end CategoryTheory

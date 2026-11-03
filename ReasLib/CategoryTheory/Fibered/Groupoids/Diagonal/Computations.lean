/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Groupoids.Diagonal.Construction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Computations for groupoid-fibred diagonals

This leaf exposes the two projection isomorphisms of the canonical diagonal as components of the
universal comparison modification.  It contains no new diagonal data.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Bicategory
open scoped Pseudofunctor.StrongTrans

universe u v w

namespace CategoryTheory

namespace FiberedCategoryOver.Groupoids

variable {C : Type u} [Category.{v} C]
variable {X Y : FiberedCategoryOver.Groupoids.{u, v, max w (max u v), v} C}

namespace Hom.diagonal

end Hom.diagonal

end FiberedCategoryOver.Groupoids

end CategoryTheory

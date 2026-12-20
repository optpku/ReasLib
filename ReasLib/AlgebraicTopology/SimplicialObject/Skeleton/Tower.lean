/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.KanExtension.Pointwise
public import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# The skeleton tower of a simplicial object

The skeleton adjunctions give canonical transition maps from the `n`-skeleton to the
`(n + 1)`-skeleton.  These maps form a sequential diagram equipped with the canonical cocone to
the original simplicial object.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CategoryTheory.SimplicialObject.Skeleton

variable {A : Type u} [Category.{v} A]

/-- The canonical transition from the `n`-skeleton of `V` to its `(n + 1)`-skeleton. -/
@[stacks 0193 "skeleton tower transition"]
noncomputable def succMap (V : SimplicialObject A) (n : ℕ)
    [Truncated.HasSkeletons A n] [Truncated.HasSkeletons A (n + 1)] :
    (sk n).obj V ⟶ (sk (n + 1)).obj V :=
  ((skAdj n).homEquiv ((truncation n).obj V) ((sk (n + 1)).obj V)).symm
    (((truncationCompTrunc (Nat.le_succ n)).app V).inv ≫
      (Truncated.trunc A (n + 1) n).map
        ((skAdj (n + 1)).unit.app ((truncation (n + 1)).obj V)) ≫
      ((truncationCompTrunc (Nat.le_succ n)).app ((sk (n + 1)).obj V)).hom)

namespace Tower

variable [∀ n, Truncated.HasSkeletons A n]

namespace diagram

end diagram

end Tower

variable [∀ n, Truncated.HasSkeletons A n]

namespace sequence

end sequence

end CategoryTheory.SimplicialObject.Skeleton

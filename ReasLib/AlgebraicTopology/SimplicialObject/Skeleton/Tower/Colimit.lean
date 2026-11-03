/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Skeleton.Tower
public import ReasLib.AlgebraicTopology.SimplexCategory.Truncated.KanExtension.FiniteConnected
public import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant

/-!
@stack 0193

# Colimit of the skeleton tower

Evaluation at a simplex is eventually constant along the skeleton tower.  The canonical cocone
is therefore a colimit degreewise and hence in the simplicial-object functor category.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CategoryTheory.SimplicialObject.Skeleton

variable {A : Type u} [Category.{v} A]
variable [∀ n, SimplicialObject.Truncated.HasPointwiseSkeletons A n]

namespace Tower

end Tower

end CategoryTheory.SimplicialObject.Skeleton

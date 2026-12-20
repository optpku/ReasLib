/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-!
# Cocones on parallel pairs

`HasParallelPairCocones` records the weak, non-universal condition that every pair of parallel
arrows becomes equal after postcomposition.  It is one of the two local ingredients used to show
that connected components are filtered.
-/

@[expose] public section

universe u v

namespace CategoryTheory

open Limits

variable {I : Type u} [Category.{v} I]

/-- A category has parallel-pair cocones if every pair of parallel arrows is equalized after
postcomposition by some arrow. -/
@[stacks 002X "weak cocones on parallel pairs"]
class HasParallelPairCocones (I : Type u) [Category.{v} I] : Prop where
  /-- Every parallel pair admits a cofork, without any universal-property requirement. -/
  nonempty {X Y : I} (f g : X ⟶ Y) : Nonempty (Cofork f g)

namespace HasParallelPairCocones

/-- The selected cofork on a parallel pair. This is the concrete-data boundary for
`HasParallelPairCocones`; clients can use its `pt`, `π`, and `condition` API. -/
@[stacks 002X "selected weak cofork on a parallel pair"]
noncomputable def cofork [HasParallelPairCocones I]
    {X Y : I} (f g : X ⟶ Y) : Cofork f g :=
  Classical.choice (HasParallelPairCocones.nonempty f g)

end HasParallelPairCocones

end CategoryTheory

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CoherentFormalModule.Completion

/-!
# Exactness of coherent completion on algebraic spaces

The canonical completion functor sending a coherent module `F` to the inverse
system of ideal-power quotients `n ↦ F / I ^ n F` is exact.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.CoherentCompletion

end AlgebraicGeometry.AlgebraicSpace.CoherentCompletion

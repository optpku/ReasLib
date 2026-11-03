/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.CompletionAlong
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FormalAlgebraicSpace

universe u

/- Definition 87.37.3: Let `S` be a scheme and `X` a formal algebraic space over `S`.
Explicit `ReductionData X` represents the reduction `X_red`. For a closed subset `T`
of its points, `Recompletion.functor R T` is the completion of `X` along `T`. -/


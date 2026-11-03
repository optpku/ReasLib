/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.MeromorphicFunction.Affine
import StacksCheckRecall

/-!
# Lemma 71.10.2

On an affine scheme étale over an algebraic space `X`, the regular-section
submonoid `S_X(U)` is the set of nonzerodivisors of `𝒪_X(U)`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Opposite
open scoped AlgebraicGeometry

universe u

/- Lemma 71.10.2: for a scheme `S` and an algebraic space `X` over `S`, if `U` is affine
and étale over `X`, then `(regularStructureSections X).obj (op U.obj)` is the set of
nonzerodivisors of `(commStructureSheafLift X).obj.obj (op U.obj)`. -/


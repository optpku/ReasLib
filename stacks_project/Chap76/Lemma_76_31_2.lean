/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.FiberDimension.Target.BaseChange

/-!
# Base change of fibre dimensions of morphisms of algebraic spaces

The target-indexed fibre dimension of a finite type morphism of algebraic
spaces is invariant under arbitrary base change.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

/- Lemma 76.31.2: Let `S` be a scheme. Let `f : X ⟶ Y` be a finite type
morphism of algebraic spaces over `S`. The function `fiberDimension f`
associates to a point of `Y` the integer discussed in Lemma 76.31.1.
If `g : Y' ⟶ Y` is a morphism and `f' : X' ⟶ Y'` is the base change of `f`,
then `fiberDimension f' = fiberDimension f ∘ Points.map g`. -/


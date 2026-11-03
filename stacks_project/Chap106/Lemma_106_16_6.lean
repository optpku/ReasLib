/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Module.Quasicoherent.TensorFullyFaithful
import StacksCheckRecall

open AlgebraicGeometry AlgebraicGeometry.AlgebraicStack CategoryTheory
open FiberedCategoryOver.Groupoids
open scoped Bicategory

universe u

/- Lemma 106.16.6. An isomorphism of the affine tensor pullback functors of two
morphisms to an algebraic stack with affine diagonal is induced by a 2-arrow. -/


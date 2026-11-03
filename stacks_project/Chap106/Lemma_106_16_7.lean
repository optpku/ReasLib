/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Module.Quasicoherent.TensorReconstruction
public import stacks_project.Chap96.Lemma_96_15_1_Tensor
import StacksCheckRecall

open AlgebraicGeometry AlgebraicGeometry.AlgebraicStack CategoryTheory
open CategoryTheory.Limits
open FiberedCategoryOver.Groupoids
open scoped Bicategory

universe u

/- Lemma 106.16.7. A right exact tensor functor from quasi-coherent modules on a
Noetherian algebraic stack with affine diagonal to modules over a ring, commuting
with direct sums, comes from a unique morphism from the spectrum of that ring. -/


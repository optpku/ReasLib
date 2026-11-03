/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
public import stacks_project.Chap96.Lemma_96_15_1_Tensor
public import stacks_project.Chap101.Definition_101_8_1_Noetherian
public import stacks_project.Chap103.Lemma_103_17_5_Abelian

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Module.Quasicoherent.FppfTensorFunctor
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Module.Coherent.Tensor
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Module.Coherent.TensorExtension

/-!
# Unique extension of right exact tensor functors from Coh to QCoh

A right exact tensor functor on coherent modules of Noetherian algebraic
stacks extends uniquely to a colimit-preserving right exact tensor functor
on quasi-coherent modules.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicStack CategoryTheory
open CategoryTheory.Limits GroupoidsOver

noncomputable section

universe u

/- Lemma 106.16.1. Right exact tensor functors on coherent modules extend
uniquely to colimit-preserving tensor functors on quasi-coherent modules. -/


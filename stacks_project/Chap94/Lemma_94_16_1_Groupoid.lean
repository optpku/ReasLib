/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.KernelPair.Groupoid

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Cone
public import stacks_project.Chap65.Lemma_65_16_3
public import stacks_project.Chap94.«94_8_2_1_FullyFaithful»
public import stacks_project.Chap94.Lemma_94_16_1_KernelPair
public import stacks_project.Chap78.Definition_78_11_1_Groupoid

import StacksCheckRecall

/-! # Kernel-pair groupoid source compatibility -/

@[expose] public section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open FiberedCategoryOver.Groupoids
open scoped Bicategory
noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicStack

end AlgebraicGeometry.AlgebraicStack

/- Lemma 94.16.1 (4): arbitrary representing spaces inherit the kernel-pair groupoid. -/


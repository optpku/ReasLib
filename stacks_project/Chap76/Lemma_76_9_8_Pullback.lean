/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap65.Lemma_65_7_3_Pullback
public import stacks_project.Chap76.Definition_76_9_1_Arrow
public import stacks_project.Chap76.Definition_76_9_1_FiniteOrder
public import stacks_project.Chap76.Lemma_76_18_1_Thickening
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening.BaseChange
import StacksCheckRecall

/-!
# Base change of thickenings of algebraic spaces

The fibre product of a thickening of algebraic spaces along an arbitrary
morphism is again a thickening, and the resulting square is a morphism of
thickenings. First-order and finite-order thickenings are likewise stable
under this base change.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

universe u

/- Lemma 76.9.8: the pullback square of a thickening induces the canonical
morphism from the pullback thickening to the original thickening. -/


/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChowGroup.SplittingPrinciple
import StacksCheckRecall

/-! # Splitting principle for Chow groups of algebraic spaces -/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u v

/- Lemma 82.31.1: A finite family of finite locally free modules on a good algebraic
space admits a projective flat splitting morphism with universally injective Chow pullback
and invertible-quotient filtrations of the prescribed ranks. -/


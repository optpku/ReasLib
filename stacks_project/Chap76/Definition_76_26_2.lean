/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap76.Lemma_76_26_3_CohenMacaulay
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.Scheme.Germ.MorphismProperty

universe u

/- Definition 76.26.2 (1): Let `S` be a scheme. Let `f : X ⟶ Y` be a morphism of
algebraic spaces over `S`. Assume the fibres of `f` are locally Noetherian
(`LocallyNoetherianFibers`). Let `x` in `Points X` and `y = Points.map f x`. We
say that `f` is Cohen–Macaulay at `x` if `f` is flat at `x` and the equivalent
conditions of Lemma 67.22.5 hold for the property `fiberStalkCohenMacaulay` of
Lemma 76.26.1. -/

/- Definition 76.26.2 (2): Let `S` be a scheme. Let `f : X ⟶ Y` be a morphism of
algebraic spaces over `S`. Assume the fibres of `f` are locally Noetherian. We
say `f` is a Cohen–Macaulay morphism if `f` is Cohen–Macaulay at every point of
`Points X`. -/


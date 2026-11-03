/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap76.Lemma_76_29_1
import StacksCheckRecall

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

/- Definition 76.29.2: Let `S` be a scheme. Let `f : X ⟶ Y` be a morphism of
algebraic spaces over `S`. Let `y` be a point of `|Y|`. We say the fibre of
`f : X ⟶ Y` at `y` is geometrically reduced if the equivalent conditions of
Lemma 76.29.1 hold, equivalently `y ∈ geometricallyReducedFiberLocus f`. -/


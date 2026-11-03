/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import stacks_project.Chap48.Lemma_48_20_6_FiniteTypeOver
public import stacks_project.Chap48.Lemma_48_20_6_NormalizedRelative

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

/- Lemma 48.20.6: if `ωX` and `ωY` are dualizing complexes normalized relative to the
same dualizing complex `ωS`, then along an `S`-morphism `f : X ⟶ Y` between schemes of finite
type over `S`, the complex `ωX` is normalized relative to `ωY`. -/


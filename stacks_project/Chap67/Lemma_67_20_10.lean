/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.PushforwardAlgebra
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory

universe u

/- Lemma 67.20.10 (1): for an affine morphism `f : X ⟶ Y` of algebraic spaces over a scheme
`S` (Stacks writes `f : Y → X`), with `A = f_* 𝒪_X`, the functor `F ↦ f_* F` is an
equivalence from quasi-coherent `𝒪_X`-modules to quasi-coherent `A`-modules. -/

/- Lemma 67.20.10 (2): an `A`-module is quasi-coherent as an `𝒪_Y`-module if and only if it
is quasi-coherent as an `A`-module. -/


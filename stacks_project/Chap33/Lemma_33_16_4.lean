/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.TangentSpace.Differentials
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

/- Lemma 33.16.4: for every morphism `f : X ⟶ S` and point `x : X`, the relative tangent
space is canonically linearly equivalent over `κ(x)` to the `𝒪_{X,x}`-linear dual of
the Kähler differentials of the induced map on stalks. -/


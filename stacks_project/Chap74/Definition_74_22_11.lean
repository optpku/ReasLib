/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.DescentData.Effectivity
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u v

/- Definition 74.22.11 (1): Pulling back an algebraic space `U` over `X` along a
family `f i : Xᵢ i ⟶ X` gives the canonical descent datum `(Xᵢ ×_X U, can)`. -/

/- Definition 74.22.11 (2): A descent datum relative to `{Xᵢ → X}` is effective
when it is isomorphic to a canonical datum `(Xᵢ ×_X U, can)`. -/


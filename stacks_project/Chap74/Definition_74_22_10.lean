/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.DescentData.Effectivity
import StacksCheckRecall

open AlgebraicGeometry CategoryTheory

universe u v

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S}

/- Definition 74.22.10 (1): the trivial descent datum of an algebraic space `U`
over `X` relative to `𝟙 X` is the identity-family datum of `U`. -/

variable (f : Y ⟶ X)

/- Definition 74.22.10 (2): pulling the trivial datum of `U` back along
`f : Y ⟶ X` yields the canonical descent datum `(Y ×_X U, can)`. -/

/- Definition 74.22.10 (3): a descent datum relative to `Y / X` is effective
when it is isomorphic to the canonical datum `(Y ×_X U, can)` for some
algebraic space `U` over `X`. -/


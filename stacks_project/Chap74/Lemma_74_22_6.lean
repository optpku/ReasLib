/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.DescentData.Pullback
import StacksCheckRecall

open AlgebraicGeometry CategoryTheory

universe u v

variable {S : Scheme.{u}} {X X' Y Y' : AlgebraicSpace S}

/- Lemma 74.22.6 (1): a commutative square of algebraic spaces over a scheme `S` induces a
pullback functor on the corresponding singleton-family categories of descent data. -/

/- Lemma 74.22.6 (2): two morphisms `f₀, f₁ : Y' ⟶ Y` completing the same commutative square
induce canonically isomorphic pullback functors on descent data. -/


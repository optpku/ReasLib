/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.DescentData.Pullback
import StacksCheckRecall

open CategoryTheory

open AlgebraicGeometry

universe u

variable {X X' S S' : Scheme.{u}}

/- Lemma 35.34.6 (1): a commutative square of scheme morphisms induces a pullback functor on
the corresponding singleton-family categories of descent data. -/

/- Lemma 35.34.6 (2): two choices of the top morphism in the commutative square induce
canonically naturally isomorphic pullback functors. -/


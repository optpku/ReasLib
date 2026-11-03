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

/- Definition 35.34.7: with the scheme morphisms and commutative square from Lemma 35.34.6,
the functor sending `(V, φ)` to its pullback `f^*(V, φ)` is the pullback functor on descent data. -/


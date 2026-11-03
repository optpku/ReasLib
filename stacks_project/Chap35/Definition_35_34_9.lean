/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.DescentData.Pullback.Family
import StacksCheckRecall

open AlgebraicGeometry CategoryTheory

universe u v w

variable {S S' : Scheme.{u}}
variable {𝒰 : SemiRepresentableFamily.Over.{v} S'}
variable {𝒱 : SemiRepresentableFamily.Over.{w} S}
variable {base : S' ⟶ S}

/- Definition 35.34.9: the componentwise functor constructed in Lemma 35.34.8, sending
scheme descent data on a target family to its pullback along a morphism of families, is the
pullback functor on descent data. -/


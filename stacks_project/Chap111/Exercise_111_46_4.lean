/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.LinearSystem.PointSum
import StacksCheckRecall

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.SchemeOverField AlgebraicGeometry.LinearSystem
open CategoryTheory.MonoidalCategory
open scoped AlgebraicGeometry

universe u

/- Exercise 111.46.4: the closed incidence subscheme parametrizes linear
combinations vanishing on the point-sum divisor, including repeated points. -/


/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Intersection.EffectiveCartier
import StacksCheckRecall

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.MonoidalCategory
open scoped AlgebraicGeometry

universe u

/- Lemma 33.45.8: intersecting a positive-dimensional proper closed subscheme with
invertible modules whose first restriction cuts out an effective Cartier divisor equals the
finite-difference intersection coefficient of the restricted tail on that divisor. -/


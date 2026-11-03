/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening.UniversalFirstOrder

/-!
# Universal first-order thickenings of algebraic spaces

A first-order thickening of algebraic spaces over a base is universal when every
compatible solid map from another first-order thickening over the same base
extends uniquely to a morphism of thickenings.
-/

open CategoryTheory AlgebraicGeometry

universe u

/- 76.15.0.1: the universal first-order thickening property and its companion API. -/


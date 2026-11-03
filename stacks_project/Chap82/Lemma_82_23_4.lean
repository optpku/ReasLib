/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IntersectionTheory.GysinCommutativity
import StacksCheckRecall

/-! # Commutativity of Gysin maps for two invertible sections -/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.DoubleZero
open CategoryTheory.MonoidalCategory

universe u

/- Lemma 82.23.4: For a good algebraic space over a dimension-function base,
Gysin maps of two arbitrary invertible-module sections commute after canonical
interchange of the iterated zero schemes. The degree is reindexed so that the
composites start in degree `k + 2` and end in degree `k`. -/


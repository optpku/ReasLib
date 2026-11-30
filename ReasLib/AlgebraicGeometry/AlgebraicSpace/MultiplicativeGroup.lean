/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.MultiplicativeGroup
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Group
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison

/-! The multiplicative group over an algebraic space and its global-unit points. -/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory
open CartesianMonoidalCategory (lift fst snd)
open scoped AlgebraicGeometry CategoryTheory.MonObj

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.MultiplicativeGroup

end AlgebraicGeometry.AlgebraicSpace.MultiplicativeGroup

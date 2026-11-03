/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ConstantGroup

/-!
# Points of the constant group algebraic space

Scheme-valued points of `G_B` over a morphism `t : ofOver T ⟶ B` are locally constant maps
`T → G`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.SchemeRealization
open scoped AlgebraicGeometry CategoryTheory MonObj MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.ConstantGroup

end AlgebraicGeometry.ConstantGroup

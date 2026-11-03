/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AdditiveGroup
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CartesianMonoidal

/-! The additive group over an algebraic space and its scheme-valued points. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped AlgebraicGeometry CategoryTheory.MonObj

universe u

namespace AlgebraicGeometry.AlgebraicSpace.AdditiveGroup

section

-- Local declaration justification (metaprogramming implementation): Exposed constructors retain private recognition and naturality proofs under Lean's module visibility rules.
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

end

end AlgebraicGeometry.AlgebraicSpace.AdditiveGroup

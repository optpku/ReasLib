/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.LocallyClosedReduction
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry AlgebraicStack TopologicalSpace CategoryTheory
open AlgebraicGeometry.Groupoids.Hom

universe u

/- Remark 100.10.5: a locally closed subset `T ⊂ Points X` of an algebraic stack
`X` over a scheme `S` has a reduced induced substack structure, obtained as the
reduced closed substack of the open substack `U` with
`Substack.Open.pointsSet U = (∂T)ᶜ`, where `∂T = closure T \ T`. -/

section

variable {S : Scheme.{u}} {X : GroupoidsOver S} 

end

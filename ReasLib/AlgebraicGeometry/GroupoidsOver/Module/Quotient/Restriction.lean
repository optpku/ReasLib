/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quotient.Small
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Associated
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.Module.Restriction

/-!
# Atlas restriction of modules on a quotient stack

For a groupoid in algebraic spaces `(U, R, s, t, c)` with quotient stack
`𝒳 = [U / R]` and atlas `x : 𝒮_U ⟶ 𝒳`, restriction of an arbitrary
`𝒪_𝒳`-module `M` to the small étale site of `U` is
`x^* M |_{U_étale}`. The induced map on Hom-spaces is
`φ ↦ x^* φ |_{U_étale}`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.GroupoidAlgebraicSpace
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}}

variable {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B)

end AlgebraicGeometry.GroupoidsOver

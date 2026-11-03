/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Cohomology
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Picard
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

noncomputable section

section

variable (X : LocallyRingedSpace.{u})

/- Exercise 111.43.6 (1): the rule `U ↦ 𝒪_X(U)ˣ` defines a sheaf of groups
`𝒪_X⁎` on a scheme or locally ringed space. -/

end

/- Exercise 111.43.6 (2): the Picard group of `X` is identified with
`H¹(X, 𝒪_X⁎)`. -/

section

variable (X : LocallyRingedSpace.{u})
variable [HasExt.{u}
  (Sheaf (Opens.grothendieckTopology X.toRingedSpace) AddCommGrpCat.{u})]

/- Exercise 111.43.6 (3): for a locally ringed space, the Picard group is
identified with `H¹(X, 𝒪_X⁎)`. -/

end

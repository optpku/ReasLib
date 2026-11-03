/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.AlgebraicSpace.Dimension.UniversallyCatenary
import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation.Transfer

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

section

variable {S : Scheme.{u}} (B : AlgebraicSpace S)
   
variable (δ : Points B → ℤ) 
variable {X : AlgebraicSpace S} (f : X ⟶ B)
  [QuasiSeparated f] [LocallyOfFiniteType f]

/- Situation 82.2.1: `S` is a scheme and `B` is an algebraic space over `S`.
We assume `B` is quasi-separated, locally Noetherian, and universally catenary,
and we are given a dimension function `δ : Points B → ℤ`. An algebraic space
`X` over `B` is good when the structure morphism `f : X ⟶ B` is quasi-separated
and locally of finite type. Then `δ_{X/B}` is `f.relativeDimensionFunction δ`,
sending `x` to `δ (Points.map f x)` plus the transcendence degree of `x / f(x)`,
and this is a dimension function by Lemma 76.32.2. -/

#check (inferInstance : QuasiSeparated f)
#check (inferInstance : LocallyOfFiniteType f)

end

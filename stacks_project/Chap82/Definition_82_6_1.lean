/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Length.Point
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.AssociatedCycle
import StacksCheckRecall

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Modules

universe u

section

variable {S : Scheme.{u}} {B X : AlgebraicSpace S}
   [IsQuasiSeparated B]
variable (f : X ⟶ B) [QuasiSeparated f] [LocallyOfFiniteType f]
variable (δ : Points B → ℤ) 

/- Definition 82.6.1 (1): In Situation 82.2.1, for good `X / B` and a coherent
`𝒪_X`-module `F`, the multiplicity of an integral closed subspace `Z ⊂ X` whose
`|Z|` is an irreducible component of `moduleSupport F` is the length of `F` at
the generic point of `Z`. -/

/- Definition 82.6.1 (2): If `dim_δ(moduleSupport F) ≤ k`, the associated `k`-cycle
is the multiplicity-weighted sum of the `δ`-dimension-`k` irreducible components
of `moduleSupport F`. -/

end

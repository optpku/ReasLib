/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ClosedSubspace.AssociatedCycle
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation.Absolute.Noetherian
import StacksCheckRecall

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

section

variable {S : Scheme.{u}} {B X : AlgebraicSpace S}
   
variable (f : X ⟶ B)  [LocallyOfFiniteType f]
variable (δ : Points B → ℤ) 

/- Definition 82.5.2 (1): In Situation 82.2.1, for good `X / B` and a closed
subspace `Y ⊂ X`, the multiplicity of an irreducible component of `Y` is the
length of `𝒪_Y` at its generic point. -/

/- Definition 82.5.2 (2): If `dim_δ(Y) ≤ k`, the associated `k`-cycle is the
multiplicity-weighted sum of the `δ`-dimension-`k` irreducible components of `Y`. -/

end

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CoequalizerGlueing
import StacksCheckRecall

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace AlgebraicGeometry.AlgebraicSpace.CoequalizerGlueing

universe u

/- 81.13.3.1: the coequalizers of the infinitesimal-neighbourhood coproducts form
 the sequential system X_1 ⟶ X_2 ⟶ X_3 ⟶ ⋯ over X. -/

section

variable {S : Scheme.{u}} {X X' Z : AlgebraicSpace S}
    (f : X' ⟶ X) (i : Z ⟶ X) [IsLocallyNoetherian X] [IsClosedImmersion i] 
     (n : ℕ)

end

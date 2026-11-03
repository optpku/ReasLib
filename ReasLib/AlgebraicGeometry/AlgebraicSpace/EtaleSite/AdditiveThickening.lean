/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.AdditiveAdjunction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening

/-!
# The additive counit along a thickening

Topological invariance of the étale site makes base-change restriction fully
faithful on sheaves. Its inverse on morphisms is dense-site sheaf gluing, and
the inverse of the geometric counit is the preimage of the geometric unit.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace.EtaleAdditive.Thickening

variable {S : Scheme.{u}} {X X' : AlgebraicSpace S} (i : X ⟶ X')

end AlgebraicGeometry.AlgebraicSpace.EtaleAdditive.Thickening

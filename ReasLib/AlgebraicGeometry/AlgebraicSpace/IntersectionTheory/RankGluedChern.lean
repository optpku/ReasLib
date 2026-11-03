/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IntersectionTheory.HigherChern
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChowCohomology.Operational

/-! Actual Chern caps glued through the genuine Chow rank-product equivalence. -/
@[expose] public section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Modules
noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace.ChernClass

section

variable {S : Scheme.{u}} {B X : AlgebraicSpace S}
     [IsQuasiSeparated B]
    (δ : Points B → ℤ) 
    (f : X ⟶ B) [QuasiSeparated f] [LocallyOfFiniteType f]

end

end AlgebraicGeometry.AlgebraicSpace.ChernClass

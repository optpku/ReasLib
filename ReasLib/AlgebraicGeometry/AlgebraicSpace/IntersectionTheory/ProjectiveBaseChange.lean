/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IntersectionTheory.TautologicalDescent

/-! The actual projectivization base-change map, on quotient classes. -/
@[expose] public section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Opposite
open CategoryTheory.InvertibleQuotient
noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace.IntersectionTheory.ProjectiveBaseChange
variable {S : Scheme.{u}} {X Y : AlgebraicSpace S}
      (g : Y ⟶ X)

end AlgebraicGeometry.AlgebraicSpace.IntersectionTheory.ProjectiveBaseChange

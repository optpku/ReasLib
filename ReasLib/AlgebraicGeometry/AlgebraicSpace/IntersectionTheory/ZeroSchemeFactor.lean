/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ClosedSubspace.ZeroSection

/-! Actual maps into the zero subspace from vanishing of the restricted section. -/
@[expose] public section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Opposite
noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace.IntersectionTheory.ZeroSchemeFactor

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S}
     
     (g : Y ⟶ X)

end AlgebraicGeometry.AlgebraicSpace.IntersectionTheory.ZeroSchemeFactor

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChowGroup.Quotient
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CycleGroup.Localization
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation.Subspace

/-!
# Chow groups of open and closed subspaces

Canonical rational-boundary subgroups, Chow quotients, and quotient maps for
subspaces with their composite structure morphisms.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {B X : AlgebraicSpace S}
   [IsQuasiSeparated B]

end AlgebraicGeometry.AlgebraicSpace

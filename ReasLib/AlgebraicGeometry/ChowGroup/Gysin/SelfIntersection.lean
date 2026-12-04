/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowGroup.FirstChern.Relative
public import ReasLib.AlgebraicGeometry.ChowGroup.Gysin.Over
public import ReasLib.AlgebraicGeometry.ChowGroup.Gysin.Relative

/-!
# First Chern and Gysin imports for self-intersection

This module reexports the relative first Chern imports for invertible modules
and the Gysin imports for their zero schemes over a base. The relative
Chow-group imports supply dimension functions on the base, and the cycle-group
imports supply transport across equal grading indices.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.ChowGroup

end AlgebraicGeometry.ChowGroup

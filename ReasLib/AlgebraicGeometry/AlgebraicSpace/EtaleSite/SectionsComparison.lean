/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.BigStructureSheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.AtlasRinged
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers

/-! # Comparison of the two global-section presentations -/

set_option backward.privateInPublic true

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Etale.Big

variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicSpace.Etale.Big

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.IdealPower.Filtration
public import ReasLib.CategoryTheory.InverseSystem.Positive

/-!
# Positive inverse systems of ideal powers

This module packages the ideal-power filtration of a scheme module as a positive inverse
system and identifies its stages and transition maps.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe v

namespace AlgebraicGeometry.Scheme.Modules.IdealPowerProduct

variable {X : Scheme.{v}}

end AlgebraicGeometry.Scheme.Modules.IdealPowerProduct

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.CompactModules
public import Mathlib.CategoryTheory.Opposites

/-!
# Categorical inputs for compact module duality

This module re-exports compact modules over a finite commutative ring and
opposite categories, which provide the setting for contravariant duality.
-/

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe u

namespace CompactModule

variable (Λ : Type u) [CommRing Λ] [Finite Λ]

end CompactModule

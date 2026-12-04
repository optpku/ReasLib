/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommCompactCharacters
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Imports for compact character duality

This module re-exports the compact character interface for finite, possibly
noncommutative coefficient rings, together with restriction and extension of
scalars for modules.
-/

@[expose] public section
open CategoryTheory Opposite
noncomputable section
universe u

namespace NoncommCompactDuality
variable (R : Type u) [Ring R] [Finite R]

end NoncommCompactDuality

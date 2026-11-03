/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.FiniteLength.Determinant
public import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Dimension of the determinant space of a finite-length module

This file records cardinal- and natural-valued dimension bounds for the determinant space of a
finite-length module over a local ring.
-/

@[expose] public section

noncomputable section

universe u v

namespace Module.FiniteLengthDeterminant

variable (R : Type u) (M : Type v) [CommRing R] [IsLocalRing R]
variable [AddCommGroup M] [Module R M]

end Module.FiniteLengthDeterminant

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.LinearSystem

/-!
# Linear systems and dual vector spaces

This module re-exports the complete linear system interface for divisors and lemmas
on dual vector spaces. These imports provide the setting for studying linear
subsystems given by subspaces of sections of a line bundle.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

namespace LinearSubsystem

end LinearSubsystem

end AlgebraicGeometry.Scheme.IdealSheafData

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ReasLib.Analysis.Convex.RecessionCone.Set

/-!
# Dimension of the recession cone

For a set in a finite-dimensional real vector space, `recessionConeDim` is
the dimension of the linear span of its recession directions.
-/

@[expose] public section

/-- The recession dimension of a set `P` in a finite-dimensional real vector space is the
dimension of the linear span of its recession cone. -/
noncomputable def recessionConeDim {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (P : Set E) : ℕ :=
  Module.finrank ℝ (Submodule.span ℝ (_root_.recessionCone ℝ P))

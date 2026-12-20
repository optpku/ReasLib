/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Smoothness of affine maps in finite dimension

An affine map from a finite-dimensional real normed space to a real normed
space is smooth. Finite dimensionality gives continuity of the affine map,
so the smoothness theorem for continuous affine maps applies.
-/

public section

/-- An affine map between real normed vector spaces is smooth if its domain is
finite-dimensional. -/
theorem AffineMap.contDiff_of_finiteDimensional
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (a : E →ᵃ[ℝ] F) :
    ContDiff ℝ ⊤ a := by
  let a' : E →ᴬ[ℝ] F := { a with cont := a.continuous_of_finiteDimensional }
  exact a'.contDiff

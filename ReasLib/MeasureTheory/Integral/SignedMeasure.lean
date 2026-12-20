/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan

/-!
# Signed Lebesgue–Stieltjes integration on a closed interval

The signed integral of a real function over [0, t] is the integral against
the positive Jordan part minus the integral against the negative Jordan part.
Each term is a Bochner set integral and uses its convention of returning zero
for a nonintegrable integrand.
-/

public section

open MeasureTheory

/-- The signed Lebesgue–Stieltjes integral on the closed interval `[0, t]`, given by subtracting
the integral against the negative Jordan part from the integral against the positive Jordan part.
Each set integral uses the usual Bochner convention of zero for a nonintegrable integrand. -/
@[expose] noncomputable def signedLebesgueStieltjesIntegralUpTo
    (F : ℝ → ℝ) (μ : SignedMeasure ℝ) (t : NNReal) : ℝ :=
  ∫ x in Set.Icc (0 : ℝ) (t : ℝ), F x ∂μ.toJordanDecomposition.posPart -
    ∫ x in Set.Icc (0 : ℝ) (t : ℝ), F x ∂μ.toJordanDecomposition.negPart

/-- The signed integral on `[0, t]` is the difference of the positive and negative Jordan
set integrals on that closed interval. -/
theorem signedLebesgueStieltjesIntegralUpTo_eq
    (F : ℝ → ℝ) (μ : SignedMeasure ℝ) (t : NNReal) :
    signedLebesgueStieltjesIntegralUpTo F μ t =
      ∫ x in Set.Icc (0 : ℝ) (t : ℝ), F x ∂μ.toJordanDecomposition.posPart -
        ∫ x in Set.Icc (0 : ℝ) (t : ℝ), F x ∂μ.toJordanDecomposition.negPart :=
  rfl

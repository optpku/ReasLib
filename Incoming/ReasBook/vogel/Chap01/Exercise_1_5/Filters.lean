/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import ReasLib.Analysis.InverseProblems.SpectralFilter.Basic

/-!
# Scalar filters in Vogel's Exercise 1.5

The two checks identify the scalar weights for TSVD and Tikhonov regularization.
-/

/- vogel | Chap01.Exercise_1_5 | ComputationalMethodsInverseProblems_Vogel_2002.Chap01.Exercise_1_5.Filters
The TSVD scalar filter `w_α(λ)` keeps the spectral component when `α ≤ λ`
and truncates it otherwise. -/
#check (_root_.SpectralFilter.tsvd : (α lam : ℝ) → ℝ)

/- The Tikhonov scalar filter `w_α(λ) = λ / (α + λ)`. -/
#check (_root_.SpectralFilter.tikhonov : (α lam : ℝ) → ℝ)

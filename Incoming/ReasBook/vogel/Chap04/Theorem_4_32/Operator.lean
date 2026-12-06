/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.GaussMarkov

/-!
# The precision-form Gauss–Markov operator

For a design matrix `K` and noise covariance `C_N`, the operator matrix is
`(Kᵀ * C_N⁻¹ * K)⁻¹ * Kᵀ * C_N⁻¹`, using the total matrix inverse.
-/

open scoped Matrix

universe u v

/- vogel | Chap04.Theorem_4_32 | ComputationalMethodsInverseProblems_Vogel_2002.Chap04.Theorem_4_32.Operator
The precision-form Gauss–Markov operator matrix.
-/
#check (_root_.LinearGaussian.gaussMarkovOperator :
  ∀ {m : Type u} {n : Type v} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n],
    Matrix m n ℝ → Matrix m m ℝ → Matrix n m ℝ)

/- The defining formula for `LinearGaussian.gaussMarkovOperator`. -/
#check (_root_.LinearGaussian.gaussMarkovOperator_def :
  ∀ {m : Type u} {n : Type v} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (K : Matrix m n ℝ) (C_N : Matrix m m ℝ),
    _root_.LinearGaussian.gaussMarkovOperator K C_N = (Kᵀ * C_N⁻¹ * K)⁻¹ * Kᵀ * C_N⁻¹)

/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.SpectralRepresentation

/-!
# Spectral formula for the influence matrix

Matching forward and reconstruction spectral representations give a weighted
diagonal formula for the influence matrix and imply its symmetry.
-/

open scoped Matrix

universe u

/- vogel | Chap07.Exercise_7_1 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Exercise_7_1
Exercise 7.1 (1). If `K = U * Matrix.diagonal s * Vᵀ` and `Rα` has the
Chapter 7 reconstruction spectral representation `(7.36)`,
then `influenceMatrix K Rα = U * Matrix.diagonal (fun i ↦ wα (s i ^ 2)) * Uᵀ`.
In the product `K * Rα`, orthogonality of `V` cancels the middle factor `Vᵀ * V`.
-/
#check (_root_.influenceMatrix_eq_spectralRep :
  ∀ {n : Type u} [Fintype n] [DecidableEq n]
    (K U V Rα : Matrix n n ℝ) (wα : ℝ → ℝ) (s : n → ℝ)
    (_ : K = U * Matrix.diagonal s * Vᵀ)
    (_ : HasReconstructionSpectralRep Rα U V wα s),
    influenceMatrix K Rα = U * Matrix.diagonal (fun i ↦ wα (s i ^ 2)) * Uᵀ)

/- Exercise 7.1 (2). Under the same SVD and filter-representation hypotheses,
`influenceMatrix K Rα` is symmetric. -/
#check (_root_.influenceMatrix_isSymm_of_filterRep :
  ∀ {n : Type u} [Fintype n] [DecidableEq n]
    (K U V Rα : Matrix n n ℝ) (wα : ℝ → ℝ) (s : n → ℝ)
    (_ : K = U * Matrix.diagonal s * Vᵀ)
    (_ : HasReconstructionSpectralRep Rα U V wα s),
    Matrix.IsSymm (influenceMatrix K Rα))

/- Multiplying a singular value by its filter quotient recovers the filter
weight, with `wα 0 = 0` handling the zero singular-value case. Entrywise, this
reduces the product of the two diagonal factors:
`Matrix.diagonal s * Matrix.diagonal (fun i ↦ wα (s i ^ 2) / s i) =
  Matrix.diagonal (fun i ↦ wα (s i ^ 2))`. -/
#check (_root_.singularValueMul_filterQuotient_eq_weight :
  ∀ {n : Type u} (wα : ℝ → ℝ) (s : n → ℝ) (_ : wα 0 = 0) (i : n),
    s i * (wα (s i ^ 2) / s i) = wα (s i ^ 2))

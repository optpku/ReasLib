/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Fourier.Matrix

/-!
# The normalized Fourier transform on complex Euclidean space

For nonzero dimension, the normalized Fourier matrix induces a unitary continuous
linear endomorphism that preserves the complex Euclidean inner product and norm.
The operator acts by the Euclidean linear map of the normalized Fourier matrix.
-/

/- vogel | Chap05.Exercise_5_6 | ComputationalMethodsInverseProblems_Vogel_2002.Chap05.Exercise_5_6
The Chapter 5 discrete Fourier transform preserves the Euclidean inner product
and hence the Euclidean norm.
-/
#check (_root_.Matrix.normalizedFourier_inner_norm_preserving :
  ∀ (n : ℕ) [NeZero n],
    (∀ x y : EuclideanSpace ℂ (Fin n),
      inner ℂ (Matrix.toEuclideanLin (Matrix.normalizedFourier n) x)
        (Matrix.toEuclideanLin (Matrix.normalizedFourier n) y) = inner ℂ x y) ∧
    (∀ x : EuclideanSpace ℂ (Fin n),
      ‖Matrix.toEuclideanLin (Matrix.normalizedFourier n) x‖ = ‖x‖))

#check (_root_.Matrix.normalizedFourierCLM :
  ∀ (n : ℕ) [NeZero n], EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))

#check (_root_.Matrix.normalizedFourierCLM_toLinearMap :
  ∀ (n : ℕ) [NeZero n],
    (Matrix.normalizedFourierCLM n).toLinearMap = Matrix.toEuclideanLin (Matrix.normalizedFourier n))

#check (_root_.Matrix.normalizedFourierCLM_apply :
  ∀ (n : ℕ) [NeZero n] (x : EuclideanSpace ℂ (Fin n)),
    Matrix.normalizedFourierCLM n x = Matrix.toEuclideanLin (Matrix.normalizedFourier n) x)

#check (_root_.Matrix.normalizedFourierCLM_mem_unitary :
  ∀ (n : ℕ) [NeZero n],
    Matrix.normalizedFourierCLM n ∈
      unitary (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)))

#check (_root_.Matrix.normalizedFourier_inner_preserving :
  ∀ (n : ℕ) [NeZero n] (x y : EuclideanSpace ℂ (Fin n)),
    inner ℂ (Matrix.normalizedFourierCLM n x) (Matrix.normalizedFourierCLM n y) = inner ℂ x y)

#check (_root_.Matrix.normalizedFourier_norm_preserving :
  ∀ (n : ℕ) [NeZero n] (x : EuclideanSpace ℂ (Fin n)),
    ‖Matrix.normalizedFourierCLM n x‖ = ‖x‖)

#check (_root_.Matrix.normalizedFourier_inner_preserving :
  ∀ (n : ℕ) [NeZero n] (x y : EuclideanSpace ℂ (Fin n)),
    inner ℂ (Matrix.toEuclideanLin (Matrix.normalizedFourier n) x)
      (Matrix.toEuclideanLin (Matrix.normalizedFourier n) y) = inner ℂ x y)

#check (_root_.Matrix.normalizedFourier_norm_preserving :
  ∀ (n : ℕ) [NeZero n] (x : EuclideanSpace ℂ (Fin n)),
    ‖Matrix.toEuclideanLin (Matrix.normalizedFourier n) x‖ = ‖x‖)

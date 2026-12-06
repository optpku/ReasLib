/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.SpecialFunctions.ChebyshevGauss
public import ReasLib.Analysis.Fourier.CosineMatrix

/-!
# Orthogonality of the normalized cosine matrix

The normalized real cosine matrix has identity column Gram matrix and belongs
to the orthogonal group in every dimension. The accompanying Chebyshev–Gauss
identities record the unweighted mode sums and discrete inner products.
-/

open scoped BigOperators Matrix
open Complex (exp I)

/- vogel | Chap05.Exercise_5_19 | ComputationalMethodsInverseProblems_Vogel_2002.Chap05.Exercise_5_19
Exercise 5.19. The explicit cosine matrix belongs to the real orthogonal group.
-/
#check (_root_.Matrix.normalizedCosine_mem_orthogonalGroup :
  ∀ n : ℕ, Matrix.normalizedCosine n ∈ Matrix.orthogonalGroup (Fin n) ℝ)

/- Over ℝ, orthogonal-group membership is definitionally unitary-group membership. -/
#check (_root_.Matrix.normalizedCosine_mem_orthogonalGroup :
  ∀ n : ℕ, Matrix.normalizedCosine n ∈ Matrix.unitaryGroup (Fin n) ℝ)

/- The product of first-kind Chebyshev polynomials with indices in `Fin n`
has degree strictly below `2 * n`. -/
#check (_root_.Polynomial.Chebyshev.degree_mul_T_lt_two_mul :
  ∀ (n : ℕ) (j k : Fin n),
    (Polynomial.Chebyshev.T ℝ (j : ℤ) * Polynomial.Chebyshev.T ℝ (k : ℤ)).degree < 2 * n)

/- The zero Chebyshev mode contributes one at every odd Chebyshev–Gauss node. -/
#check (_root_.Polynomial.Chebyshev.sum_eval_T_zero_gauss :
  ∀ n : ℕ,
    ∑ i : Fin n,
      (Polynomial.Chebyshev.T ℝ 0).eval
        (Real.cos (((2 * (i : ℝ) + 1) / (2 * n)) * Real.pi)) = n)

/- The geometric denominator is nonzero when the mode is not divisible by `2 * n`. -/
#check (@_root_.Complex.exp_int_mul_pi_div_ne_one_of_not_dvd :
  ∀ {n : ℕ} {m : ℤ}, n ≠ 0 → (¬ (2 * n : ℤ) ∣ m) →
    exp (m / n * Real.pi * I) ≠ 1)

/- The odd-grid exponential mode sum has a geometric closed form with a parity factor. -/
#check (@_root_.Complex.sum_range_exp_gauss_eq :
  ∀ {n : ℕ} {m : ℤ}, n ≠ 0 → (¬ (2 * n : ℤ) ∣ m) →
    ∑ i ∈ Finset.range n, exp ((m * (((2 * i + 1 : ℝ) / (2 * n)) * Real.pi)) * I) =
      (exp (m / (2 * n) * Real.pi * I) / (exp (m / n * Real.pi * I) - 1)) * ((-1) ^ m - 1))

/- The doubled cosine mode sums to zero on the odd Chebyshev–Gauss grid
when its index is not divisible by `2 * n`. -/
#check (_root_.Real.sum_range_two_mul_cos_gauss_eq_zero :
  ∀ (n : ℕ) (m : ℤ), (¬ (2 * n : ℤ) ∣ m) →
    ∑ i ∈ Finset.range n,
      2 * Real.cos ((m : ℝ) * (((2 * i + 1 : ℝ) / (2 * n)) * Real.pi)) = 0)

/- The same doubled cosine sum with `Fin n` indexing. -/
#check (_root_.Real.sum_fin_two_mul_cos_gauss_eq_zero :
  ∀ (n : ℕ) (m : ℤ), (¬ (2 * n : ℤ) ∣ m) →
    ∑ i : Fin n,
      2 * Real.cos ((m : ℝ) * (((2 * (i : ℝ) + 1) / (2 * n)) * Real.pi)) = 0)

/- A Chebyshev mode with index not divisible by `2 * n` sums to zero on the grid. -/
#check (_root_.Polynomial.Chebyshev.sum_eval_T_gauss_eq_zero_of_not_dvd :
  ∀ (n : ℕ) (m : ℤ), (¬ (2 * n : ℤ) ∣ m) →
    ∑ i : Fin n,
      (Polynomial.Chebyshev.T ℝ m).eval
        (Real.cos (((2 * (i : ℝ) + 1) / (2 * n)) * Real.pi)) = 0)

/- The unweighted inner product of Chebyshev evaluations on the odd grid
is zero off the diagonal, `n` for the constant mode, and `n / 2` otherwise. -/
#check (_root_.Polynomial.Chebyshev.sum_eval_T_mul_eval_T_gauss :
  ∀ n : ℕ, n ≠ 0 → ∀ j k : Fin n,
    ∑ i : Fin n,
      (Polynomial.Chebyshev.T ℝ (j : ℤ)).eval
          (Real.cos (((2 * (i : ℝ) + 1) / (2 * n)) * Real.pi)) *
        (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval
          (Real.cos (((2 * (i : ℝ) + 1) / (2 * n)) * Real.pi)) =
      if j = k then if j.1 = 0 then (n : ℝ) else (n : ℝ) / 2 else 0)

/- The same discrete inner product expressed in cosine modes. -/
#check (_root_.Real.sum_cos_mul_cos_gauss :
  ∀ n : ℕ, n ≠ 0 → ∀ j k : Fin n,
    ∑ i : Fin n,
      Real.cos ((j : ℝ) * (((2 * (i : ℝ) + 1) / (2 * n)) * Real.pi)) *
        Real.cos ((k : ℝ) * (((2 * (i : ℝ) + 1) / (2 * n)) * Real.pi)) =
      if j = k then if j.1 = 0 then (n : ℝ) else (n : ℝ) / 2 else 0)

/- In each matrix entry, the transpose times the normalized cosine matrix
agrees with the identity matrix. -/
#check (_root_.Matrix.normalizedCosine_transpose_mul_self_apply :
  ∀ n : ℕ, n ≠ 0 → ∀ j k : Fin n,
    ((Matrix.normalizedCosine n)ᵀ * Matrix.normalizedCosine n) j k =
      (1 : Matrix (Fin n) (Fin n) ℝ) j k)

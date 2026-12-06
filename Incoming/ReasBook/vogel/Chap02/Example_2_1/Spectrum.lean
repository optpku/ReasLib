/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
public import Mathlib.Order.Filter.Extr
public import ReasLib.Analysis.Matrix.SpectrumExtrema
public import ReasLib.Analysis.Matrix.EuclideanAction

/-!
# Spectral extrema of real matrices

The real spectrum of a symmetric matrix on a nonempty finite index type attains its extrema.
For a positive-definite matrix these extrema bound its quadratic form on Euclidean space.
-/

public section

universe u

/- vogel | Chap02.Example_2_1 | ComputationalMethodsInverseProblems_Vogel_2002.Chap02.Example_2_1.Spectrum
The source quantity `λ_min(A)` is the infimum of the real spectrum of `A`. -/
#check (@_root_.Matrix.lambdaMin :
  ∀ {n : Type u} [Fintype n] [DecidableEq n], Matrix n n ℝ → ℝ)

/- The source quantity `λ_max(A)` is the supremum of the real spectrum of `A`. -/
#check (@_root_.Matrix.lambdaMax :
  ∀ {n : Type u} [Fintype n] [DecidableEq n], Matrix n n ℝ → ℝ)

/- `λ_min(A)` is the infimum of the real spectrum of `A`. -/
#check (@_root_.Matrix.lambdaMin_eq_sInf_spectrum :
  ∀ {n : Type u} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ),
    Matrix.lambdaMin A = sInf (spectrum ℝ A))

/- `λ_max(A)` is the supremum of the real spectrum of `A`. -/
#check (@_root_.Matrix.lambdaMax_eq_sSup_spectrum :
  ∀ {n : Type u} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ),
    Matrix.lambdaMax A = sSup (spectrum ℝ A))

/- A Hermitian real matrix over a nonempty finite index type has nonempty real spectrum. -/
#check (@_root_.Matrix.realSpectrum_nonempty :
  ∀ {n : Type u} [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Matrix n n ℝ), A.IsHermitian → (spectrum ℝ A).Nonempty)

/- For a Hermitian real matrix, `λ_min(A)` belongs to the real spectrum. -/
#check (@_root_.Matrix.IsHermitian.lambdaMin_mem_spectrum :
  ∀ {n : Type u} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ}, A.IsHermitian → Matrix.lambdaMin A ∈ spectrum ℝ A)

/- For a Hermitian real matrix, `λ_max(A)` belongs to the real spectrum. -/
#check (@_root_.Matrix.IsHermitian.lambdaMax_mem_spectrum :
  ∀ {n : Type u} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ}, A.IsHermitian → Matrix.lambdaMax A ∈ spectrum ℝ A)

/- Example 2.1 (7): for a symmetric real matrix, `λ_min(A)` is an eigenvalue
of the induced linear operator. -/
#check (@_root_.Matrix.IsHermitian.hasEigenvalue_lambdaMin :
  ∀ {n : Type u} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ}, A.IsHermitian →
    Module.End.HasEigenvalue A.toEuclideanLin (Matrix.lambdaMin A))

/- Example 2.1 (8): for a symmetric real matrix, `λ_max(A)` is an eigenvalue
of the induced linear operator. -/
#check (@_root_.Matrix.IsHermitian.hasEigenvalue_lambdaMax :
  ∀ {n : Type u} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ}, A.IsHermitian →
    Module.End.HasEigenvalue A.toEuclideanLin (Matrix.lambdaMax A))

/- Every eigenvalue of a Hermitian real matrix lies in `[λ_min(A), λ_max(A)]`. -/
#check (@_root_.Matrix.IsHermitian.eigenvalues_mem_Icc_spectralExtrema :
  ∀ {n : Type u} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (i : n),
    Matrix.lambdaMin A ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ Matrix.lambdaMax A)

/- Applying a Hermitian real matrix scales each orthonormal eigenbasis coordinate by its eigenvalue. -/
#check (@_root_.Matrix.IsHermitian.repr_toEuclideanLin_apply :
  ∀ {n : Type u} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (x : EuclideanSpace ℝ n) (i : n),
    (hA.eigenvectorBasis.repr (A.toEuclideanLin x)) i =
      hA.eigenvalues i * (hA.eigenvectorBasis.repr x i))

/- The quadratic form is the eigenvalue-weighted sum of squared orthonormal eigenbasis coordinates. -/
#check (@_root_.Matrix.IsHermitian.inner_toEuclideanLin_eq_sum_eigenvalues :
  ∀ {n : Type u} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (x : EuclideanSpace ℝ n),
    inner ℝ (A.toEuclideanLin x) x =
      ∑ i, hA.eigenvalues i * (hA.eigenvectorBasis.repr x i) ^ 2)

/- For a positive-definite real matrix, the spectral infimum is nonnegative. -/
#check (@_root_.Matrix.spectralInf_nonneg_of_posDef :
  ∀ {n : Type u} [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Matrix n n ℝ), A.PosDef → 0 ≤ sInf (spectrum ℝ A))

/- For a positive-definite real matrix, the spectral supremum is nonnegative. -/
#check (@_root_.Matrix.spectralSup_nonneg_of_posDef :
  ∀ {n : Type u} [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Matrix n n ℝ), A.PosDef → 0 ≤ sSup (spectrum ℝ A))

/- A positive-definite real matrix has strictly positive `λ_min(A)`. -/
#check (@_root_.Matrix.lambdaMin_pos_of_posDef :
  ∀ {n : Type u} [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Matrix n n ℝ), A.PosDef → 0 < Matrix.lambdaMin A)

/- A positive-definite real matrix has strictly positive `λ_max(A)`. -/
#check (@_root_.Matrix.lambdaMax_pos_of_posDef :
  ∀ {n : Type u} [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Matrix n n ℝ), A.PosDef → 0 < Matrix.lambdaMax A)

/- Subtracting `c • 1` from `A` acts on vectors as subtracting `c • f`. -/
#check (@_root_.Matrix.lowerShift_toEuclideanLin_apply :
  ∀ {n : Type u} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (c : ℝ) (f : EuclideanSpace ℝ n),
    (A - c • (1 : Matrix n n ℝ)).toEuclideanLin f = A.toEuclideanLin f - c • f)

/- The upper spectral shift acts on vectors as `c • f - A f`. -/
#check (@_root_.Matrix.upperShift_toEuclideanLin_apply :
  ∀ {n : Type u} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (c : ℝ) (f : EuclideanSpace ℝ n),
    (c • (1 : Matrix n n ℝ) - A).toEuclideanLin f = c • f - A.toEuclideanLin f)

/- Positive semidefiniteness makes the induced quadratic form nonnegative. -/
#check (@_root_.Matrix.inner_toEuclideanLin_nonneg_of_posSemidef :
  ∀ {n : Type u} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ), A.PosSemidef → ∀ f : EuclideanSpace ℝ n,
    0 ≤ inner ℝ (A.toEuclideanLin f) f)

/- Subtracting `λ_min(A) • 1` from an SPD matrix leaves a positive-semidefinite matrix. -/
#check (@_root_.Matrix.spectralLowerShift_posSemidef :
  ∀ {n : Type u} [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Matrix n n ℝ), A.PosDef → (A - Matrix.lambdaMin A • (1 : Matrix n n ℝ)).PosSemidef)

/- Subtracting an SPD matrix from `λ_max(A) • 1` leaves a positive-semidefinite matrix. -/
#check (@_root_.Matrix.spectralUpperShift_posSemidef :
  ∀ {n : Type u} [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Matrix n n ℝ), A.PosDef → (Matrix.lambdaMax A • (1 : Matrix n n ℝ) - A).PosSemidef)

/- A lower positive-semidefinite shift gives a lower quadratic-form bound. -/
#check (@_root_.Matrix.inner_toEuclideanLin_ge_normSq_of_sub_posSemidef :
  ∀ {n : Type u} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (c : ℝ),
    (A - c • (1 : Matrix n n ℝ)).PosSemidef → ∀ f : EuclideanSpace ℝ n,
    c * ‖f‖ ^ 2 ≤ inner ℝ (A.toEuclideanLin f) f)

/- An upper positive-semidefinite shift gives an upper quadratic-form bound. -/
#check (@_root_.Matrix.inner_toEuclideanLin_le_normSq_of_sub_posSemidef :
  ∀ {n : Type u} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (c : ℝ),
    (c • (1 : Matrix n n ℝ) - A).PosSemidef → ∀ f : EuclideanSpace ℝ n,
    inner ℝ (A.toEuclideanLin f) f ≤ c * ‖f‖ ^ 2)

/- Example 2.1 (7): for an SPD matrix, `λ_min(A)` gives the lower quadratic-form bound. -/
#check (@_root_.Matrix.lambdaMin_mul_normSq_le_inner_toEuclideanLin :
  ∀ {n : Type u} [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Matrix n n ℝ), A.PosDef → ∀ f : EuclideanSpace ℝ n,
    Matrix.lambdaMin A * ‖f‖ ^ 2 ≤ inner ℝ (A.toEuclideanLin f) f)

/- Example 2.1 (8): for an SPD matrix, `λ_max(A)` gives the upper quadratic-form bound. -/
#check (@_root_.Matrix.inner_toEuclideanLin_le_lambdaMax_mul_normSq :
  ∀ {n : Type u} [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Matrix n n ℝ), A.PosDef → ∀ f : EuclideanSpace ℝ n,
    inner ℝ (A.toEuclideanLin f) f ≤ Matrix.lambdaMax A * ‖f‖ ^ 2)

namespace Matrix.IsHermitian

variable {n : Type u} [Fintype n] [DecidableEq n]

/-- Every eigenvalue of a Hermitian real matrix lies between the spectral extrema. -/
theorem eigenvalue_mem_Icc_lambdaMin_lambdaMax [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (i : n) :
    Matrix.lambdaMin A ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ Matrix.lambdaMax A :=
  hA.eigenvalues_mem_Icc_spectralExtrema i

/-- In the orthonormal eigenbasis of a Hermitian real matrix, applying the matrix
scales the `i`-th coordinate by the `i`-th eigenvalue. -/
theorem repr_toEuclideanLin_eq_eigenvalue_mul_repr
    {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (x : EuclideanSpace ℝ n) (i : n) :
    (hA.eigenvectorBasis.repr (A.toEuclideanLin x)) i =
      hA.eigenvalues i * (hA.eigenvectorBasis.repr x i) :=
  hA.repr_toEuclideanLin_apply x i

/-- The quadratic form of a Hermitian real matrix is the eigenvalue-weighted sum
of squared coordinates in its orthonormal eigenbasis. -/
theorem inner_toEuclideanLin_eq_sum_eigenvalues_mul_sq_repr
    {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (x : EuclideanSpace ℝ n) :
    inner ℝ (A.toEuclideanLin x) x =
      ∑ i, hA.eigenvalues i * (hA.eigenvectorBasis.repr x i) ^ 2 :=
  hA.inner_toEuclideanLin_eq_sum_eigenvalues x

end Matrix.IsHermitian

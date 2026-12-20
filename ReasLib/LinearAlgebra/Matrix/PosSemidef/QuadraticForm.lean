/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hermitian symmetry from quadratic-form nonnegativity

A finite complex matrix is Hermitian if every value of its quadratic form
`xᴴ A x` is nonnegative in the complex order. Evaluating on standard basis vectors
forces the diagonal entries to be real. Evaluating on `eᵢ + eⱼ` and `eᵢ + I eⱼ`
then forces the off-diagonal entries to occur in conjugate pairs.
-/

open scoped ComplexOrder

namespace Matrix

/-- Probing a matrix by scalar multiples of standard basis vectors
extracts the corresponding entry with the expected scalar weights. -/
private lemma quadraticForm_single_scalarPair {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n)
    (a b : ℂ) :
    dotProduct (star (Pi.single i a)) (A.mulVec (Pi.single j b)) = star a * A i j * b := by
  -- Reduce to the `i,j` entry after evaluating the unique nonzero row and column coordinates.
  rw [Pi.star_single, Matrix.mulVec_single, single_dotProduct]
  simp [mul_assoc]

/-- Evaluating the quadratic form on two standard basis vectors reads
off the corresponding matrix entry. -/
private lemma quadraticForm_single_pair {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    dotProduct (star (Pi.single i (1 : ℂ))) (A.mulVec (Pi.single j 1)) = A i j := by
  -- Specialize the scalar-weighted basis probe to coefficients `1` and `1`.
  simpa only [star_one, one_mul, mul_one] using
    (quadraticForm_single_scalarPair A i j (1 : ℂ) 1)

/-- The quadratic form of `A` on a basis vector reads off a diagonal
entry. -/
private lemma quadraticForm_single {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    dotProduct (star (Pi.single i (1 : ℂ))) (A.mulVec (Pi.single i 1)) = A i i := by
  -- Specialize the basis-pair evaluation to the diagonal.
  exact quadraticForm_single_pair A i i

/-- Probing the quadratic form on `e_i + e_j` exposes the sum of the
four matrix entries in the `i,j` block. -/
private lemma quadraticForm_single_add_single {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    dotProduct (star (Pi.single i (1 : ℂ) + Pi.single j 1))
        (A.mulVec (Pi.single i 1 + Pi.single j 1)) =
      A i i + A i j + A j i + A j j := by
  -- Expand by bilinearity and read off the four basis-vector interactions.
  rw [star_add, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
  rw [quadraticForm_single_pair, quadraticForm_single_pair, quadraticForm_single_pair,
    quadraticForm_single_pair]
  simp [add_assoc]

/-- Probing the quadratic form on `e_i + I e_j` expresses it in terms of the
diagonal entries and the imaginary-weighted off-diagonal entries. -/
private lemma quadraticForm_single_addI_single {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    dotProduct (star (Pi.single i (1 : ℂ) + Pi.single j Complex.I))
        (A.mulVec (Pi.single i 1 + Pi.single j Complex.I)) =
      A i i + A i j * Complex.I - Complex.I * A j i + A j j := by
  -- Normalize the `I`-weighted basis vector into a scalar multiple and then expand bilinearly.
  have hsingleI : Pi.single j Complex.I = Complex.I • (Pi.single j (1 : ℂ) : Fin n → ℂ) := by
    ext k
    simp [Pi.single_apply]
  rw [hsingleI, star_add, star_smul, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct]
  rw [dotProduct_add]
  rw [dotProduct_add]
  rw [dotProduct_smul, smul_dotProduct]
  simp_rw [Pi.star_single]
  have hstarI : star (Complex.I : ℂ) = -(Complex.I : ℂ) := by
    simp
  rw [hstarI]
  -- Proof comment: the remaining basis probes collapse by `single_dotProduct`, and the final
  -- coefficient simplification is exactly `I^2 = -1`.
  simp only [star_one, Matrix.mulVec_single, MulOpposite.op_one, one_smul, single_dotProduct,
    Matrix.col_apply, one_mul, smul_eq_mul, neg_mul, neg_smul, dotProduct_smul, neg_dotProduct,
    smul_dotProduct, mul_neg]
  have hdiagI : -(Complex.I * (Complex.I * A j j)) = A j j := by
    have hmul : Complex.I * (Complex.I * A j j) = -A j j := by
      calc
        Complex.I * (Complex.I * A j j) = (Complex.I ^ 2) * A j j := by
          rw [pow_two, mul_assoc]
        _ = (-1 : ℂ) * A j j := by rw [Complex.I_sq]
        _ = -A j j := by ring
    rw [hmul]
    ring
  calc
    A i i + Complex.I * A i j + (-(Complex.I * A j i) + -(Complex.I * (Complex.I * A j j)))
        = A i i + Complex.I * A i j - Complex.I * A j i + A j j := by
            rw [hdiagI]
            ring
    _ = A i i + A i j * Complex.I - Complex.I * A j i + A j j := by
          ring

/-- A complex matrix whose quadratic form is always nonnegative is
Hermitian. -/
public lemma isHermitian_of_nonneg_quadraticForm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (h : ∀ c : Fin n → ℂ, 0 ≤ dotProduct (star c) (A.mulVec c)) : A.IsHermitian := by
  refine Matrix.IsHermitian.ext ?_
  intro i j
  -- The diagonal probes force the diagonal entries to be real.
  have hDiag_i := h (Pi.single i (1 : ℂ))
  rw [quadraticForm_single] at hDiag_i
  have hDiag_j := h (Pi.single j (1 : ℂ))
  rw [quadraticForm_single] at hDiag_j
  have hDiagIm_i : 0 = (A i i).im := (Complex.nonneg_iff.mp hDiag_i).2
  have hDiagIm_j : 0 = (A j j).im := (Complex.nonneg_iff.mp hDiag_j).2
  -- The `e_i + e_j` probe controls the sum of the imaginary parts.
  have hSum := h (Pi.single i (1 : ℂ) + Pi.single j 1)
  rw [quadraticForm_single_add_single] at hSum
  have hSumIm : 0 = (A i i + A i j + A j i + A j j).im := (Complex.nonneg_iff.mp hSum).2
  simp only [Complex.add_im] at hSumIm
  -- The `e_i + I e_j` probe controls the real parts.
  have hI := h (Pi.single i (1 : ℂ) + Pi.single j Complex.I)
  rw [quadraticForm_single_addI_single] at hI
  have hIIm : 0 = (A i i + A i j * Complex.I - Complex.I * A j i + A j j).im :=
    (Complex.nonneg_iff.mp hI).2
  have hRe : (A j i).re = (A i j).re := by
    simp only [Complex.add_im, Complex.sub_im, Complex.mul_I_im, Complex.I_mul_im] at hIIm
    linarith [hIIm, hDiagIm_i, hDiagIm_j]
  have hIm : -(A j i).im = (A i j).im := by
    linarith [hSumIm, hDiagIm_i, hDiagIm_j]
  -- Matching real parts and opposite imaginary parts gives the Hermitian relation.
  exact Complex.ext hRe hIm

end Matrix

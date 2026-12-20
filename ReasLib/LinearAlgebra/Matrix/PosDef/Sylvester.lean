/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Sylvester's criterion for two-by-two Hermitian matrices

A complex Hermitian matrix of size two is determined by its two real diagonal entries
and its upper-right entry. For a nonzero first diagonal entry, a unit upper triangular
congruence gives a diagonal factorization. The determinant is the product of the
diagonal entries minus the squared norm of the upper-right entry. Positivity of the
first diagonal entry and of the determinant implies positive definiteness.
-/

@[expose] public section

open scoped ComplexOrder

namespace ADMM.UnitCircle

/-- Explicit Hermitian two-by-two matrix, with real diagonal coordinates. -/
noncomputable def hermitianTwoByTwo (a d : ℝ) (b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(a : ℂ), b; star b, (d : ℂ)]

end ADMM.UnitCircle

namespace Matrix

open ADMM.UnitCircle (hermitianTwoByTwo)

/-- The two-by-two matrix with real diagonal entries and conjugate off-diagonal
entries is Hermitian. -/
theorem isHermitian_hermitianTwoByTwo (a d : ℝ) (b : ℂ) :
    (hermitianTwoByTwo a d b).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [hermitianTwoByTwo]

/-- For a nonzero first pivot, the Hermitian matrix is the congruence of a diagonal
matrix by a unit upper triangular matrix. -/
theorem hermitianTwoByTwo_factorization {a d : ℝ} {b : ℂ} (ha : a ≠ 0) :
    hermitianTwoByTwo a d b =
      (!![(1 : ℂ), b / (a : ℂ); 0, 1]).conjTranspose *
        Matrix.diagonal ![(a : ℂ), (((a * d - Complex.normSq b) / a : ℝ) : ℂ)] *
        !![(1 : ℂ), b / (a : ℂ); 0, 1] := by
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hermitianTwoByTwo, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two]
  · field_simp
  · field_simp
  · rw [Complex.normSq_eq_conj_mul_self]
    field_simp
    ring

end Matrix

namespace ADMM.UnitCircle

/-- The explicit Hermitian matrix is positive definite if its first pivot and the
determinant expression `a * d - Complex.normSq b` are both strictly positive. -/
theorem hermitianTwoByTwo_posDef {a d : ℝ} {b : ℂ}
    (ha : 0 < a) (hdet : 0 < a * d - Complex.normSq b) :
    (hermitianTwoByTwo a d b).PosDef := by
  let L : Matrix (Fin 2) (Fin 2) ℂ := !![1, b / (a : ℂ); 0, 1]
  have hD : (Matrix.diagonal
      ![(a : ℂ), (((a * d - Complex.normSq b) / a : ℝ) : ℂ)]).PosDef := by
    apply Matrix.PosDef.diagonal
    intro i
    fin_cases i
    · exact Complex.zero_lt_real.mpr ha
    · exact Complex.zero_lt_real.mpr (div_pos hdet ha)
  have hL : Function.Injective L.mulVec := by
    intro x y hxy
    have h0 := congrFun hxy 0
    have h1 := congrFun hxy 1
    simp [L, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    funext i
    fin_cases i
    · simpa [h1] using h0
    · exact h1
  rw [Matrix.hermitianTwoByTwo_factorization ha.ne']
  exact hD.conjTranspose_mul_mul_same hL

/-- The determinant of the explicit Hermitian matrix is the real polynomial
`a * d - Complex.normSq b` coerced to ℂ. -/
theorem hermitianTwoByTwo_det (a d : ℝ) (b : ℂ) :
    (hermitianTwoByTwo a d b).det = ((a * d - Complex.normSq b : ℝ) : ℂ) := by
  simp [hermitianTwoByTwo, Matrix.det_fin_two]
  rw [Complex.normSq_eq_conj_mul_self]
  ring

/-- A complex Hermitian matrix on `Fin 2` is recovered from the real parts of its
diagonal entries and its upper-right entry. -/
theorem hermitian_eq_twoByTwo {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.IsHermitian) :
    A = hermitianTwoByTwo (A 0 0).re (A 1 1).re (A 0 1) := by
  have hdiag (i : Fin 2) : A i i = ((A i i).re : ℂ) := by
    have h := congrArg Complex.im (hA.apply i i)
    have hi : (A i i).im = 0 := by simp at h; linarith
    apply Complex.ext <;> simp [hi]
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [hermitianTwoByTwo] using hdiag 0
  · simp [hermitianTwoByTwo]
  · simpa [hermitianTwoByTwo] using (hA.apply 1 0).symm
  · simpa [hermitianTwoByTwo] using hdiag 1

end ADMM.UnitCircle

namespace Matrix.IsHermitian

open ADMM.UnitCircle
  (hermitianTwoByTwo hermitian_eq_twoByTwo hermitianTwoByTwo_det hermitianTwoByTwo_posDef)

/-- A complex Hermitian two-by-two matrix whose diagonal and upper-right entries
share a real factor `d` is `d` times the Hermitian matrix formed from the real
parts of the residual diagonal entries and the residual upper-right entry.
Taking real parts allows the factor to be zero and imposes no realness
assumption on the residual diagonal entries. -/
theorem eq_smul_hermitianTwoByTwo_of_entries {Q : Matrix (Fin 2) (Fin 2) ℂ}
    (hQ : Q.IsHermitian) (d : ℝ) (a b c : ℂ)
    (h00 : Q 0 0 = (d : ℂ) * a) (h11 : Q 1 1 = (d : ℂ) * b)
    (h01 : Q 0 1 = (d : ℂ) * c) :
    Q = (d : ℂ) • hermitianTwoByTwo a.re b.re c := by
  conv_lhs => rw [hermitian_eq_twoByTwo hQ]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hermitianTwoByTwo, h00, h11, h01, Complex.mul_re]

/-- A complex Hermitian matrix on `Fin 2` is positive definite if the real parts of
its first diagonal entry and its determinant are both strictly positive. -/
theorem posDef_of_sylvester_fin_two {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.IsHermitian)
    (ha : 0 < (A 0 0).re) (hdet : 0 < A.det.re) : A.PosDef := by
  have hform := hermitian_eq_twoByTwo hA
  have hd : 0 < (A 0 0).re * (A 1 1).re - Complex.normSq (A 0 1) := by
    have h := congrArg Complex.re (hermitianTwoByTwo_det (A 0 0).re (A 1 1).re (A 0 1))
    rw [← hform] at h
    simpa only [Complex.ofReal_re] using hdet.trans_le h.le
  rw [hform]
  exact hermitianTwoByTwo_posDef ha hd

end Matrix.IsHermitian

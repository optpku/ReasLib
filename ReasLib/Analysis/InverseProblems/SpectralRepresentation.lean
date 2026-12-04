/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
-/

module

import ReasLib.LinearAlgebra.Matrix.OrthogonalGroup
import ReasLib.Analysis.Matrix.EuclideanAction

public import ReasLib.Analysis.InverseProblems.InfluenceMatrix
public import ReasLib.Analysis.InverseProblems.PredictiveRisk
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Spectral representations of reconstruction and influence matrices

A reconstruction matrix has diagonal weights `w (s i ^ 2) / s i` between
orthogonal singular bases, with `w 0 = 0`. For a matching forward matrix, the
two composition orders act with weights `w (s i ^ 2)` in the data and solution
bases, respectively. The influence matrix is symmetric, and reconstruction
outputs are orthogonal to the forward kernel.

The diagonal formulas express traces, including traces of squared residual and
Gram matrices, as sums of scalar weights. The normalized squared residual also
has a sum formula in singular coordinates.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 7.
-/

public section

noncomputable section

open scoped BigOperators Matrix

universe u

section

variable {n : Type u} [Fintype n] [DecidableEq n]

/-- An influence matrix `A` has this spectral representation when `U` is orthogonal
and diagonalizes `A` with weights `w (s i ^ 2)`. -/
structure HasInfluenceMatrixSpectralRep
    (A U : Matrix n n ℝ) (w : ℝ → ℝ) (s : n → ℝ) : Prop where
  orthogonal : U ∈ Matrix.orthogonalGroup n ℝ
  eq_spectralRep : A = U * Matrix.diagonal (fun i ↦ w (s i ^ 2)) * Uᵀ

namespace HasInfluenceMatrixSpectralRep

set_option linter.defProp false in
/-- Certify the influence matrix representation from orthogonality of `U` and
the diagonalization of `A` with weights `w (s i ^ 2)`. -/
def ofOrthogonalEq
    {U A : Matrix n n ℝ} {w : ℝ → ℝ} {s : n → ℝ}
    (hU : U ∈ Matrix.orthogonalGroup n ℝ)
    (hA : A = U * Matrix.diagonal (fun i ↦ w (s i ^ 2)) * Uᵀ) :
    HasInfluenceMatrixSpectralRep A U w s :=
  ⟨hU, hA⟩

/-- The influence matrix representation is equivalent to orthogonality of `U`
and the weighted diagonalization of `A`. -/
theorem iff
    (A U : Matrix n n ℝ) (w : ℝ → ℝ) (s : n → ℝ) :
    HasInfluenceMatrixSpectralRep A U w s ↔
      U ∈ Matrix.orthogonalGroup n ℝ ∧
        A = U * Matrix.diagonal (fun i ↦ w (s i ^ 2)) * Uᵀ := by
  constructor
  · intro h
    exact ⟨h.orthogonal, h.eq_spectralRep⟩
  · rintro ⟨hU, hA⟩
    exact ofOrthogonalEq hU hA

/-- An influence matrix with an orthogonal spectral representation is symmetric. -/
theorem isSymm
    {Aα U : Matrix n n ℝ} {wα : ℝ → ℝ} {s : n → ℝ}
    (hAα : HasInfluenceMatrixSpectralRep Aα U wα s) :
    Matrix.IsSymm Aα := by
  -- Expand the stored spectral representation and transpose it directly.
  rw [Matrix.IsSymm, hAα.eq_spectralRep]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
    Matrix.mul_assoc]

/-- The trace of an influence matrix with an orthogonal spectral representation
is the sum of its filter weights `wα (s i ^ 2)`. -/
theorem trace_eq_sum
    {Aα U : Matrix n n ℝ} {wα : ℝ → ℝ} {s : n → ℝ}
    (hAα : HasInfluenceMatrixSpectralRep Aα U wα s) :
    Matrix.trace Aα = ∑ i, wα (s i ^ 2) := by
  rw [hAα.eq_spectralRep]
  exact
    Matrix.trace_orthogonal_conj_diagonal (U := U) (fun i ↦ wα (s i ^ 2)) hAα.orthogonal

/-- For an influence matrix with an orthogonal spectral representation, the trace
of its Gram matrix equals the trace of its square. -/
theorem trace_transpose_mul_eq_trace_sq
    {Aα U : Matrix n n ℝ} {wα : ℝ → ℝ} {s : n → ℝ}
    (hAα : HasInfluenceMatrixSpectralRep Aα U wα s) :
    Matrix.trace (Aαᵀ * Aα) = Matrix.trace (Aα ^ 2) := by
  have hsymm : Matrix.IsSymm Aα := hAα.isSymm
  -- Symmetry identifies `Aαᵀ` with `Aα`, after which the product is exactly `Aα ^ 2`.
  calc
    Matrix.trace (Aαᵀ * Aα) = Matrix.trace (Aα * Aα) := by
      rw [hsymm.eq]
    _ = Matrix.trace (Aα ^ 2) := by
      rw [pow_two]

/-- The trace of the square of an influence matrix with an orthogonal spectral
representation is the sum of the squared filter weights `(wα (s i ^ 2)) ^ 2`. -/
theorem trace_sq_eq_sum
    {Aα U : Matrix n n ℝ} {wα : ℝ → ℝ} {s : n → ℝ}
    (hAα : HasInfluenceMatrixSpectralRep Aα U wα s) :
    Matrix.trace (Aα ^ 2) = ∑ i, (wα (s i ^ 2)) ^ 2 := by
  -- Normalize the square to the same orthogonal basis with squared diagonal weights.
  rw [hAα.eq_spectralRep, Matrix.sq_orthogonal_conj_diagonal (U := U) (hU := hAα.orthogonal)]
  exact
    Matrix.trace_orthogonal_conj_diagonal (U := U) (fun i ↦ (wα (s i ^ 2)) ^ 2) hAα.orthogonal

/-- Subtracting the identity from a spectrally represented influence matrix
subtracts one from each filter weight in the same orthogonal basis. -/
theorem sub_one_eq_orthogonalDiagonal
    {A U : Matrix n n ℝ} {w : ℝ → ℝ} {s : n → ℝ}
    (hA : HasInfluenceMatrixSpectralRep A U w s) :
    A - 1 = U * Matrix.diagonal (fun i ↦ w (s i ^ 2) - 1) * Uᵀ := by
  have hUUt : U * Uᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff n ℝ).mp hA.orthogonal
  rw [hA.eq_spectralRep, ← Matrix.diagonal_sub, Matrix.diagonal_one, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_one, hUUt]

/-- If the influence matrix and forward factorization share the left basis
`U`, the signed residual operator composed with `K` has diagonal
coefficients `(w (s i ^ 2) - 1) * s i` between the left and right bases. -/
theorem sub_one_mul_forward_eq
    {A K U V : Matrix n n ℝ} {w : ℝ → ℝ} {s : n → ℝ}
    (hA : HasInfluenceMatrixSpectralRep A U w s)
    (hK : K = U * Matrix.diagonal s * Vᵀ) :
    (A - 1) * K =
      U * Matrix.diagonal (fun i ↦ (w (s i ^ 2) - 1) * s i) * Vᵀ := by
  have hUtU : Uᵀ * U = 1 :=
    (Matrix.mem_orthogonalGroup_iff' n ℝ).mp hA.orthogonal
  rw [hA.sub_one_eq_orthogonalDiagonal, hK]
  calc
    _ = U * Matrix.diagonal (fun i ↦ w (s i ^ 2) - 1) * (Uᵀ * U) *
          Matrix.diagonal s * Vᵀ := by simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun i ↦ w (s i ^ 2) - 1) *
          Matrix.diagonal s * Vᵀ := by rw [hUtU, Matrix.mul_one]
    _ = _ := by rw [Matrix.mul_assoc U, Matrix.diagonal_mul_diagonal]

/-- For a spectrally represented influence matrix, the trace of the squared
signed residual operator is the sum of the squared filter deviations from one. -/
theorem trace_sub_one_sq_eq_sum
    {A U : Matrix n n ℝ} {w : ℝ → ℝ} {s : n → ℝ}
    (hA : HasInfluenceMatrixSpectralRep A U w s) :
    Matrix.trace ((A - 1) ^ 2) = ∑ i, (w (s i ^ 2) - 1) ^ 2 := by
  rw [hA.sub_one_eq_orthogonalDiagonal,
    Matrix.sq_orthogonal_conj_diagonal (U := U) (hU := hA.orthogonal)]
  exact Matrix.trace_orthogonal_conj_diagonal
    (fun i ↦ (w (s i ^ 2) - 1) ^ 2) hA.orthogonal

/-- With an orthogonal right factor `V` and matching left spectral basis
`U`, the normalized squared deterministic residual for `K fTrue` is the
sum of squared right coordinates of `fTrue` weighted by squared singular values
and squared filter deviations. -/
theorem predictiveRisk_residual_forward_eq_sum
    {A K U V : Matrix n n ℝ} {w : ℝ → ℝ} {s : n → ℝ} {fTrue : EuclideanSpace ℝ n}
    (hA : HasInfluenceMatrixSpectralRep A U w s)
    (_hV : V ∈ Matrix.orthogonalGroup n ℝ)
    (hK : K = U * Matrix.diagonal s * Vᵀ) :
    predictiveRisk (regularizedResidual A (K.toEuclideanLin fTrue)) =
      (1 / (Fintype.card n : ℝ)) *
        ∑ i : n, (w (s i ^ 2) - 1) ^ 2 * s i ^ 2 * (((Vᵀ).toEuclideanLin fTrue) i) ^ 2 := by
  let D := Matrix.diagonal (fun i ↦ (w (s i ^ 2) - 1) * s i)
  have hForward : (A - 1) * K = U * D * Vᵀ := hA.sub_one_mul_forward_eq hK
  rw [regularizedResidual_eq, Matrix.toEuclideanLin_mul_apply, hForward,
    ← Matrix.toEuclideanLin_mul_apply (U * D) Vᵀ,
    ← Matrix.toEuclideanLin_mul_apply U D,
    predictiveRisk_toEuclideanLin_eq_of_orthogonal U hA.orthogonal]
  dsimp only [D]
  rw [predictiveRisk_diagonal_eq_sum, div_eq_inv_mul, one_div]
  congr 1
  exact Finset.sum_congr rfl (fun i _ ↦ by rw [mul_pow])

end HasInfluenceMatrixSpectralRep

/-- If orthogonal `U` diagonalizes `Aα` with weights `wα (s i ^ 2)`,
the trace of `1 - Aα` is the dimension minus the sum of those weights. -/
theorem Matrix.trace_one_sub_eq_card_sub_sum_of_spectralRep
    (Aα U : Matrix n n ℝ) (wα : ℝ → ℝ) (s : n → ℝ)
    (hU : U ∈ Matrix.orthogonalGroup n ℝ)
    (hAα : Aα = U * Matrix.diagonal (fun i ↦ wα (s i ^ 2)) * U.transpose) :
    Matrix.trace (1 - Aα) = (Fintype.card n : ℝ) - ∑ i, wα (s i ^ 2) := by
  let hRep : HasInfluenceMatrixSpectralRep Aα U wα s :=
    HasInfluenceMatrixSpectralRep.ofOrthogonalEq hU hAα
  rw [Matrix.trace_sub, Matrix.trace_one,
    HasInfluenceMatrixSpectralRep.trace_eq_sum hRep]

/-- A reconstruction matrix `R` has this filter representation when `w 0 = 0`,
`U` and `V` are orthogonal, and `R = V * diagonal (fun i ↦ w (s i ^ 2) / s i) * Uᵀ`. -/
structure HasReconstructionSpectralRep
    (R U V : Matrix n n ℝ) (w : ℝ → ℝ) (s : n → ℝ) : Prop where
  filter_zero : w 0 = 0
  orthogonalU : U ∈ Matrix.orthogonalGroup n ℝ
  orthogonalV : V ∈ Matrix.orthogonalGroup n ℝ
  eq_spectralRep : R = V * Matrix.diagonal (fun i ↦ w (s i ^ 2) / s i) * Uᵀ

namespace HasReconstructionSpectralRep

set_option linter.defProp false in
/-- Certify the reconstruction matrix representation from `w 0 = 0`, orthogonality
of `U` and `V`, and the matrix formula with weights `w (s i ^ 2) / s i`. -/
def ofOrthogonalEq
    {w : ℝ → ℝ} {U V R : Matrix n n ℝ} {s : n → ℝ}
    (hw0 : w 0 = 0)
    (hU : U ∈ Matrix.orthogonalGroup n ℝ)
    (hV : V ∈ Matrix.orthogonalGroup n ℝ)
    (hR : R = V * Matrix.diagonal (fun i ↦ w (s i ^ 2) / s i) * Uᵀ) :
    HasReconstructionSpectralRep R U V w s :=
  ⟨hw0, hU, hV, hR⟩

/-- The reconstruction matrix representation is equivalent to `w 0 = 0`,
orthogonality of both factors, and the weighted matrix formula for `R`. -/
theorem iff
    (R U V : Matrix n n ℝ) (w : ℝ → ℝ) (s : n → ℝ) :
    HasReconstructionSpectralRep R U V w s ↔
      w 0 = 0 ∧
        U ∈ Matrix.orthogonalGroup n ℝ ∧
          V ∈ Matrix.orthogonalGroup n ℝ ∧
            R = V * Matrix.diagonal (fun i ↦ w (s i ^ 2) / s i) * Uᵀ := by
  constructor
  · intro h
    exact ⟨h.filter_zero, h.orthogonalU, h.orthogonalV, h.eq_spectralRep⟩
  · rintro ⟨hw0, hU, hV, hR⟩
    exact ofOrthogonalEq hw0 hU hV hR

/-- For a reconstruction matrix with the filter representation, the trace of its
Gram matrix is the sum of `(wα (s i ^ 2)) ^ 2 / (s i ^ 2)` over the singular values. -/
theorem trace_transpose_mul_eq_sum
    {Rα U V : Matrix n n ℝ} {wα : ℝ → ℝ} {s : n → ℝ}
    (hRα : HasReconstructionSpectralRep Rα U V wα s) :
    Matrix.trace (Rαᵀ * Rα) = ∑ i, (wα (s i ^ 2)) ^ 2 / (s i ^ 2) := by
  rw [hRα.eq_spectralRep,
    Matrix.transpose_mul_self_orthogonal_diagonal (U := U) (V := V)
      (c := fun i ↦ wα (s i ^ 2) / s i) hRα.orthogonalV]
  calc
    Matrix.trace
        (U * Matrix.diagonal (fun i ↦ (wα (s i ^ 2) / s i) ^ 2) * Uᵀ)
        = ∑ i, (wα (s i ^ 2) / s i) ^ 2 := by
            exact
              Matrix.trace_orthogonal_conj_diagonal (U := U)
                (fun i ↦ (wα (s i ^ 2) / s i) ^ 2) hRα.orthogonalU
    _ = ∑ i, (wα (s i ^ 2)) ^ 2 / (s i ^ 2) := by
          -- Normalize each scalar square quotient to the source expression.
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [div_pow]

end HasReconstructionSpectralRep

omit [Fintype n] [DecidableEq n] in
/-- Multiplying a singular value by its filter quotient recovers the filter
weight `wα (s i ^ 2)`. The hypothesis `wα 0 = 0` covers zero singular values. -/
lemma singularValueMul_filterQuotient_eq_weight
    (wα : ℝ → ℝ) (s : n → ℝ) (hw0 : wα 0 = 0) :
    ∀ i, s i * (wα (s i ^ 2) / s i) = wα (s i ^ 2) := by
  intro i
  -- Split on the singular value so the zero-denominator case is handled by `hw0`.
  by_cases hs : s i = 0
  · simp [hs, hw0]
  · exact mul_div_cancel₀ (wα (s i ^ 2)) hs

namespace HasReconstructionSpectralRep

variable {K U V Rα : Matrix n n ℝ} {wα : ℝ → ℝ} {s : n → ℝ}

/-- If `K` and `Rα` have matching forward and reconstruction factorizations,
`Rα * K` acts diagonally in the solution coordinates `V` with weights `wα (s i ^ 2)`. -/
theorem mul_forward_eq
    (hRα : HasReconstructionSpectralRep Rα U V wα s)
    (hK : K = U * Matrix.diagonal s * Vᵀ) :
    Rα * K = V * Matrix.diagonal (fun i ↦ wα (s i ^ 2)) * Vᵀ := by
  have hUtU : Uᵀ * U = 1 :=
    (Matrix.mem_orthogonalGroup_iff' n ℝ).mp hRα.orthogonalU
  have hDiagonal :
      Matrix.diagonal (fun i ↦ wα (s i ^ 2) / s i) * Matrix.diagonal s =
        Matrix.diagonal (fun i ↦ wα (s i ^ 2)) := by
    rw [Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun i ↦
      (mul_comm _ _).trans (singularValueMul_filterQuotient_eq_weight wα s hRα.filter_zero i))
  calc
    Rα * K =
        V * Matrix.diagonal (fun i ↦ wα (s i ^ 2) / s i) * (Uᵀ * U) *
          Matrix.diagonal s * Vᵀ := by
      rw [hRα.eq_spectralRep, hK]
      simp only [Matrix.mul_assoc]
    _ = V * (Matrix.diagonal (fun i ↦ wα (s i ^ 2) / s i) * Matrix.diagonal s) * Vᵀ := by
      rw [hUtU, Matrix.mul_one, Matrix.mul_assoc V]
    _ = _ := by rw [hDiagonal]

omit [Fintype n] [DecidableEq n] in
/-- Multiplying the squared-denominator filter quotient by the singular value
recovers the filter quotient with a single power of the singular value in the denominator. -/
private lemma singularValueMul_filterSquareQuotient_eq_filterQuotient
    (wα : ℝ → ℝ) (s : n → ℝ) (hw0 : wα 0 = 0) :
    ∀ i, s i * (if s i = 0 then 0 else wα (s i ^ 2) / (s i ^ 2)) =
      wα (s i ^ 2) / s i := by
  intro i
  by_cases hs : s i = 0
  · simp [hs, hw0]
  · rw [ite_eq_right hs, pow_two, div_mul_eq_div_div, mul_div_assoc', mul_div_cancel_left₀ _ hs]

/-- Every output of a reconstruction with matching filter and forward factorizations
belongs to the orthogonal complement of the forward kernel. -/
theorem toEuclideanLin_mem_kerOrthogonal
    (hRα : HasReconstructionSpectralRep Rα U V wα s)
    (hK : K = U * Matrix.diagonal s * Vᵀ)
    (x : EuclideanSpace ℝ n) :
    Rα.toEuclideanLin x ∈ K.toEuclideanLin.kerᗮ := by
  let c : n → ℝ := fun i ↦ if s i = 0 then 0 else wα (s i ^ 2) / (s i ^ 2)
  let C : Matrix n n ℝ := U * Matrix.diagonal c * Uᵀ
  have hUtU : Uᵀ * U = 1 :=
    (Matrix.mem_orthogonalGroup_iff' n ℝ).mp hRα.orthogonalU
  have hDiagonal :
      Matrix.diagonal s * Matrix.diagonal c =
        Matrix.diagonal (fun i ↦ wα (s i ^ 2) / s i) := by
    rw [Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal
      (funext (singularValueMul_filterSquareQuotient_eq_filterQuotient wα s hRα.filter_zero))
  have hFactor : Kᵀ * C = Rα := by
    calc
      Kᵀ * C = V * Matrix.diagonal s * (Uᵀ * U) * Matrix.diagonal c * Uᵀ := by
        rw [hK]
        simp only [C, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
          Matrix.mul_assoc]
      _ = V * (Matrix.diagonal s * Matrix.diagonal c) * Uᵀ := by
        rw [hUtU, Matrix.mul_one, Matrix.mul_assoc V]
      _ = Rα := by rw [hDiagonal, hRα.eq_spectralRep]
  have hAdj : K.toEuclideanLin.adjoint = Kᵀ.toEuclideanLin := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.toEuclideanLin_conjTranspose_eq_adjoint K).symm
  rw [LinearMap.orthogonal_ker]
  exact ⟨C.toEuclideanLin x, by rw [hAdj, Matrix.toEuclideanLin_mul_apply, hFactor]⟩

end HasReconstructionSpectralRep

/-- When `wα 0 = 0`, the product of the singular-value and filter-quotient
diagonal matrices is the diagonal matrix of spectral filter weights. -/
private lemma singularValueDiagonal_mul_filterDiagonal_eq
    (wα : ℝ → ℝ) (s : n → ℝ) (hw0 : wα 0 = 0) :
    Matrix.diagonal s * Matrix.diagonal (fun i ↦ wα (s i ^ 2) / s i) =
      Matrix.diagonal (fun i ↦ wα (s i ^ 2)) := by
  -- Rewrite the diagonal product entrywise using the scalar quotient identity.
  simpa [Matrix.diagonal_mul_diagonal] using
    congrArg Matrix.diagonal
      (funext (singularValueMul_filterQuotient_eq_weight wα s hw0))

/-- If `K = U * Matrix.diagonal s * Vᵀ` and `Rα` has the reconstruction
spectral representation with filter `wα`, the influence matrix `K * Rα`
has spectral weights `wα (s i ^ 2)` in the orthogonal basis `U`. -/
theorem influenceMatrix_eq_spectralRep
    (K U V Rα : Matrix n n ℝ) (wα : ℝ → ℝ) (s : n → ℝ)
    (hK : K = U * Matrix.diagonal s * Vᵀ)
    (hRα : HasReconstructionSpectralRep Rα U V wα s) :
    influenceMatrix K Rα = U * Matrix.diagonal (fun i ↦ wα (s i ^ 2)) * Uᵀ := by
  have hVtV : Vᵀ * V = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (n := n) (R := ℝ)).mp hRα.orthogonalV
  -- Expand `Aα = K * Rα` and reassociate so the orthogonal cancellation is explicit.
  calc
    influenceMatrix K Rα
        = U * Matrix.diagonal s * (Vᵀ * V) *
            Matrix.diagonal (fun i ↦ wα (s i ^ 2) / s i) * Uᵀ := by
          rw [influenceMatrix_def, hK, hRα.eq_spectralRep]
          simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal s * Matrix.diagonal (fun i ↦ wα (s i ^ 2) / s i) * Uᵀ := by
          -- Use orthogonality of `V` to collapse the middle factor to the identity.
          rw [hVtV]
          simp only [Matrix.mul_assoc, Matrix.mul_one]
    _ = U * Matrix.diagonal (fun i ↦ wα (s i ^ 2)) * Uᵀ := by
          -- Collapse the remaining diagonal product via the scalar filter identity.
          simpa [Matrix.mul_assoc] using
            congrArg (fun M ↦ U * M * Uᵀ)
              (singularValueDiagonal_mul_filterDiagonal_eq wα s hRα.filter_zero)

/-- The product of a forward matrix and a matching spectral reconstruction has
the filter weights `w (s i ^ 2)` in the orthogonal left basis `U`. -/
theorem HasReconstructionSpectralRep.influenceMatrix
    {K R U V : Matrix n n ℝ} {w : ℝ → ℝ} {s : n → ℝ}
    (hR : HasReconstructionSpectralRep R U V w s)
    (hK : K = U * Matrix.diagonal s * Vᵀ) :
    HasInfluenceMatrixSpectralRep (_root_.influenceMatrix K R) U w s :=
  HasInfluenceMatrixSpectralRep.ofOrthogonalEq hR.orthogonalU
    (influenceMatrix_eq_spectralRep K U V R w s hK hR)

/-- The influence matrix `K * Rα` is symmetric when `K` has the factorization
`U * Matrix.diagonal s * Vᵀ` and `Rα` has the matching reconstruction spectral
representation with filter `wα`. -/
theorem influenceMatrix_isSymm_of_filterRep
    (K U V Rα : Matrix n n ℝ) (wα : ℝ → ℝ) (s : n → ℝ)
    (hK : K = U * Matrix.diagonal s * Vᵀ)
    (hRα : HasReconstructionSpectralRep Rα U V wα s) :
    Matrix.IsSymm (influenceMatrix K Rα) :=
  -- Reuse the spectral-representation symmetry theorem after computing `Aα`.
  HasInfluenceMatrixSpectralRep.isSymm <|
    HasInfluenceMatrixSpectralRep.ofOrthogonalEq hRα.orthogonalU
      (influenceMatrix_eq_spectralRep K U V Rα wα s hK hRα)

/-- In the orthogonal coordinates of a diagonalized influence matrix, the signed
regularized residual is obtained by multiplying each data coordinate by its
spectral filter weight minus one. -/
theorem regularizedResidual_in_spectralCoordinates
    (A U : Matrix n n ℝ) (w : ℝ → ℝ) (s : n → ℝ)
    (d ξ : EuclideanSpace ℝ n)
    (hU : U ∈ Matrix.orthogonalGroup n ℝ)
    (hA : A = U * Matrix.diagonal (fun i ↦ w (s i ^ 2)) * Uᵀ)
    (hξ : Uᵀ.toEuclideanLin d = ξ) :
    Uᵀ.toEuclideanLin (regularizedResidual A d) =
      Matrix.toEuclideanLin (Matrix.diagonal (fun i ↦ w (s i ^ 2) - 1)) ξ := by
  have hUtU : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' n ℝ).mp hU
  have hLeft :
      Uᵀ * (A - 1) = Matrix.diagonal (fun i ↦ w (s i ^ 2) - 1) * Uᵀ := by
    calc
      Uᵀ * (A - 1) = Uᵀ * A - Uᵀ := by
        rw [Matrix.mul_sub, Matrix.mul_one]
      _ = (Uᵀ * U) * Matrix.diagonal (fun i ↦ w (s i ^ 2)) * Uᵀ - Uᵀ := by
        rw [hA]
        simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i ↦ w (s i ^ 2)) * Uᵀ - Uᵀ := by
        rw [hUtU, Matrix.one_mul]
      _ = (Matrix.diagonal (fun i ↦ w (s i ^ 2)) - 1) * Uᵀ := by
        rw [Matrix.sub_mul, Matrix.one_mul]
      _ = Matrix.diagonal (fun i ↦ w (s i ^ 2) - 1) * Uᵀ := by
        rw [← Matrix.diagonal_one, ← Matrix.diagonal_sub]
  rw [regularizedResidual_eq, Matrix.toEuclideanLin_mul_apply, hLeft,
    ← Matrix.toEuclideanLin_mul_apply, hξ]

/-- For a forward matrix and reconstruction matrix with matching spectral
representations, the predictive risk of the regularized residual is the
dimension-normalized sum of squared data coordinates weighted by the squared
filter complements in the left orthogonal basis. -/
theorem predictiveRisk_regularizedResidual_eq_spectralSum
    (K U V Rα : Matrix n n ℝ) (wα : ℝ → ℝ) (s : n → ℝ)
    (d ξ : EuclideanSpace ℝ n)
    (hK : K = U * Matrix.diagonal s * Vᵀ)
    (hRα : HasReconstructionSpectralRep Rα U V wα s)
    (hξ : Uᵀ.toEuclideanLin d = ξ) :
    predictiveRisk (regularizedResidual (influenceMatrix K Rα) d) =
      (∑ i : n, (1 - wα (s i ^ 2)) ^ 2 * (ξ i) ^ 2) / (Fintype.card n : ℝ) := by
  have hA := influenceMatrix_eq_spectralRep K U V Rα wα s hK hRα
  have hCoords :=
    regularizedResidual_in_spectralCoordinates (influenceMatrix K Rα) U wα s d ξ
      hRα.orthogonalU hA hξ
  have hRisk := predictiveRisk_toEuclideanLin_eq_of_orthogonal Uᵀ
    (Matrix.transpose_mem_orthogonalGroup U hRα.orthogonalU)
    (regularizedResidual (influenceMatrix K Rα) d)
  rw [← hRisk, hCoords, predictiveRisk_diagonal_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sub_sq_comm (wα (s i ^ 2)) 1]

end

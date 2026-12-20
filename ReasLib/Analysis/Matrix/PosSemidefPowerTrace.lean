/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Matrix.PosSemidefCone
public import ReasLib.Analysis.Matrix.SymmetricFrobenius
import ReasLib.Analysis.Matrix.Fan
import ReasLib.LinearAlgebra.Matrix.OrthogonalGroup
import ReasLib.LinearAlgebra.Matrix.PosSemidef.Trace
import ReasLib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Tactic.Linarith

/-!
# Trace bounds for powers of positive semidefinite matrices

For a positive semidefinite matrix `X`, a real symmetric direction `H`,
and nonnegative exponents `p` and `q`, the mixed trace
`trace ((X^p H X^q)ᵀ H)` is bounded by the Frobenius pairing of
`X^(p+q)` with `H²`. The proof diagonalizes `X` and compares weighted sums
of squared entries. An eigenvalue pairing bounds the Frobenius pairing.
The powers of `X` use the nonunital functional calculus.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course* (2004), Chapter 6.
-/

public section

open Matrix
open scoped MatrixOrder NNReal RealSymmetricMatrixSpace

noncomputable section

namespace Matrix

/-- For nonnegative bases, the sum of the two mixed power products is bounded by the
sum of the pure powers at the combined exponent. -/
private theorem mixed_rpow_scalar_le_sum_of_powers
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (p q : ℝ≥0) :
    a ^ (p : ℝ) * b ^ (q : ℝ) + a ^ (q : ℝ) * b ^ (p : ℝ)
      ≤ a ^ ((p + q : ℝ≥0) : ℝ) + b ^ ((p + q : ℝ≥0) : ℝ) := by
  -- First prove the ordered branch `a ≤ b`; the other branch follows by swapping the scalars.
  have hordered :
      ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → x ≤ y →
        x ^ (p : ℝ) * y ^ (q : ℝ) + x ^ (q : ℝ) * y ^ (p : ℝ)
          ≤ x ^ ((p + q : ℝ≥0) : ℝ) + y ^ ((p + q : ℝ≥0) : ℝ) := by
    intro x y hx hy hxy
    -- Monotonicity of `rpow` makes the two scalar differences nonnegative.
    have hxp : x ^ (p : ℝ) ≤ y ^ (p : ℝ) :=
      Real.rpow_le_rpow hx hxy p.2
    have hxq : x ^ (q : ℝ) ≤ y ^ (q : ℝ) :=
      Real.rpow_le_rpow hx hxy q.2
    have hnonneg :
        0 ≤ (y ^ (p : ℝ) - x ^ (p : ℝ)) * (y ^ (q : ℝ) - x ^ (q : ℝ)) := by
      exact mul_nonneg (sub_nonneg.mpr hxp) (sub_nonneg.mpr hxq)
    -- Expanding that nonnegative product gives exactly the desired rearrangement inequality.
    have hxpq : x ^ ((p + q : ℝ≥0) : ℝ) = x ^ (p : ℝ) * x ^ (q : ℝ) := by
      simpa using (Real.rpow_add_of_nonneg hx p.2 q.2)
    have hypq : y ^ ((p + q : ℝ≥0) : ℝ) = y ^ (p : ℝ) * y ^ (q : ℝ) := by
      simpa using (Real.rpow_add_of_nonneg hy p.2 q.2)
    nlinarith [hnonneg, hxpq, hypq]
  rcases le_total a b with hab | hba
  · exact hordered ha hb hab
  · simpa [add_comm, add_left_comm, add_assoc, mul_comm, mul_left_comm, mul_assoc] using
      hordered hb ha hba

/-- For symmetric `K` and nonnegative weights `lam`, the sum of mixed power weights
against squared entries of `K` is bounded by the sum with the combined row exponent. -/
theorem sum_mixed_rpow_mul_sq_le
    {ι : Type*} [Fintype ι] {p q : ℝ≥0} {lam : ι → ℝ} {K : Matrix ι ι ℝ}
    (hK : K.IsSymm) (hlam : ∀ i : ι, 0 ≤ lam i) :
    (∑ i : ι, ∑ j : ι, lam i ^ (q : ℝ) * (K i j) ^ (2 : ℕ) * lam j ^ (p : ℝ))
      ≤
        ∑ i : ι, ∑ j : ι, lam i ^ (((p + q : ℝ≥0)) : ℝ) * (K i j) ^ (2 : ℕ) := by
  have hsymm : ∀ i j : ι, K j i = K i j := by
    intro i j
    have hij : K i j = K j i := by
      simpa [Matrix.transpose_apply] using congrArg (fun M : Matrix ι ι ℝ ↦ M j i) hK.eq
    exact hij.symm
  let mixedSum : ℝ :=
    ∑ i : ι, ∑ j : ι, lam i ^ (q : ℝ) * (K i j) ^ (2 : ℕ) * lam j ^ (p : ℝ)
  let powerSum : ℝ :=
    ∑ i : ι, ∑ j : ι, lam i ^ (((p + q : ℝ≥0)) : ℝ) * (K i j) ^ (2 : ℕ)
  have hswapMixed :
      mixedSum =
        ∑ i : ι, ∑ j : ι, lam j ^ (q : ℝ) * (K i j) ^ (2 : ℕ) * lam i ^ (p : ℝ) := by
    -- Swap the indices `(i,j)` and use symmetry of `K` to return to the original matrix entry.
    calc
      mixedSum
          = ∑ i : ι, ∑ j : ι, lam i ^ (q : ℝ) * (K j i) ^ (2 : ℕ) * lam j ^ (p : ℝ) := by
              unfold mixedSum
              refine Finset.sum_congr rfl ?_
              intro i hi
              refine Finset.sum_congr rfl ?_
              intro j hj
              rw [hsymm j i]
      _ = ∑ j : ι, ∑ i : ι, lam i ^ (q : ℝ) * (K j i) ^ (2 : ℕ) * lam j ^ (p : ℝ) := by
            rw [Finset.sum_comm]
      _ = ∑ i : ι, ∑ j : ι, lam j ^ (q : ℝ) * (K i j) ^ (2 : ℕ) * lam i ^ (p : ℝ) := by
            rfl
  have hswapPower :
      powerSum =
        ∑ i : ι, ∑ j : ι, lam j ^ (((p + q : ℝ≥0)) : ℝ) * (K i j) ^ (2 : ℕ) := by
    -- The same index swap keeps the pure power-weighted square sum unchanged.
    calc
      powerSum
          = ∑ i : ι, ∑ j : ι, lam i ^ (((p + q : ℝ≥0)) : ℝ) * (K j i) ^ (2 : ℕ) := by
              unfold powerSum
              refine Finset.sum_congr rfl ?_
              intro i hi
              refine Finset.sum_congr rfl ?_
              intro j hj
              rw [hsymm j i]
      _ = ∑ j : ι, ∑ i : ι, lam i ^ (((p + q : ℝ≥0)) : ℝ) * (K j i) ^ (2 : ℕ) := by
            rw [Finset.sum_comm]
      _ = ∑ i : ι, ∑ j : ι, lam j ^ (((p + q : ℝ≥0)) : ℝ) * (K i j) ^ (2 : ℕ) := by
            rfl
  have hdouble :
      mixedSum + mixedSum ≤ powerSum + powerSum := by
    -- Average the `(i,j)` and `(j,i)` scalar bounds obtained from
    -- `mixed_rpow_scalar_le_sum_of_powers`.
    calc
      mixedSum + mixedSum
          = ∑ i : ι, ∑ j : ι,
              (lam i ^ (q : ℝ) * (K i j) ^ (2 : ℕ) * lam j ^ (p : ℝ) +
                lam j ^ (q : ℝ) * (K i j) ^ (2 : ℕ) * lam i ^ (p : ℝ)) := by
              nth_rewrite 2 [hswapMixed]
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl ?_
              intro i hi
              rw [← Finset.sum_add_distrib]
      _ ≤ ∑ i : ι, ∑ j : ι,
            (lam i ^ (((p + q : ℝ≥0)) : ℝ) * (K i j) ^ (2 : ℕ) +
              lam j ^ (((p + q : ℝ≥0)) : ℝ) * (K i j) ^ (2 : ℕ)) := by
            refine Finset.sum_le_sum ?_
            intro i hi
            refine Finset.sum_le_sum ?_
            intro j hj
            have hsq_nonneg : 0 ≤ (K i j) ^ (2 : ℕ) := by positivity
            have hscalar :
                lam j ^ (p : ℝ) * lam i ^ (q : ℝ) + lam j ^ (q : ℝ) * lam i ^ (p : ℝ)
                  ≤ lam j ^ (((p + q : ℝ≥0)) : ℝ) + lam i ^ (((p + q : ℝ≥0)) : ℝ) :=
              mixed_rpow_scalar_le_sum_of_powers (hlam j) (hlam i) p q
            have hmul := mul_le_mul_of_nonneg_right hscalar hsq_nonneg
            simpa [mul_add, add_mul, add_comm, add_left_comm, add_assoc, mul_comm, mul_left_comm,
              mul_assoc] using hmul
      _ = powerSum + powerSum := by
            nth_rewrite 2 [hswapPower]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl ?_
            intro i hi
            rw [← Finset.sum_add_distrib]
  -- Cancel the duplicated sums to recover the desired inequality.
  nlinarith

end Matrix

namespace RealSymmetricMatrixSpace

variable {n : ℕ}

/-- Conjugating a positive nonnegative-real power of a positive semidefinite matrix
by its eigenbasis gives the diagonal matrix of the powered eigenvalues. -/
private theorem conjugatedPsdPower_eq_diagonalRpow
    {r : ℝ≥0} (hr : 0 < r) (X : 𝕊^n₊) :
    let hX := (mem_iff_isSymm.mp X.val.property).isHermitian_of_real
    let U := hX.eigenvectorUnitary
    star (U : Matrix (Fin n) (Fin n) ℝ) * (X ^ r).val.val * U.val =
      diagonal (fun i ↦ hX.eigenvalues i ^ (r : ℝ)) := by
  dsimp only
  have hX := (mem_iff_isSymm.mp X.val.property).isHermitian_of_real
  let U := hX.eigenvectorUnitary
  let conj := Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) U
  have heval : (X ^ r).val.val = conj (diagonal (fun i ↦ hX.eigenvalues i ^ (r : ℝ))) := by
    rw [PositiveSemidefiniteCone.coe_pow, CFC.nnrpow_eq_rpow hr,
      CFC.rpow_eq_cfc_real (Matrix.nonneg_iff_posSemidef.mpr X.property), hX.cfc_eq]
    simp [Matrix.IsHermitian.cfc, conj, U, Function.comp_def]
  change conj.symm (X ^ r).val.val = _
  rw [heval, conj.symm_apply_apply]

/-- In the eigenbasis of `X`, the mixed power trace has diagonal factors
with weights given by the `q`th and `p`th powers of its eigenvalues. -/
private theorem mixedPowerTrace_eq_diagonalWeightedTrace
    {p q : ℝ≥0} (hp : 0 < p) (hq : 0 < q) (X : 𝕊^n₊)
    (H : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    let hX := (mem_iff_isSymm.mp X.val.property).isHermitian_of_real
    let U := hX.eigenvectorUnitary
    let K := star (U : Matrix (Fin n) (Fin n) ℝ) * H.val * U.val
    trace (((X ^ p).val.val * H.val * (X ^ q).val.val)ᵀ * H.val) =
      trace (diagonal (fun i ↦ hX.eigenvalues i ^ (q : ℝ)) * K *
        diagonal (fun j ↦ hX.eigenvalues j ^ (p : ℝ)) * K) := by
  let hX := (mem_iff_isSymm.mp X.val.property).isHermitian_of_real
  let U := hX.eigenvectorUnitary
  dsimp only
  rw [Matrix.transpose_mul, Matrix.transpose_mul, (mem_iff_isSymm.mp H.property).eq,
    (mem_iff_isSymm.mp (X ^ p).val.property).eq, (mem_iff_isSymm.mp (X ^ q).val.property).eq,
    ← Matrix.mul_assoc (X ^ q).val.val H.val (X ^ p).val.val]
  let conj := (Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) U).symm
  have htrace : trace ((X ^ q).val.val * H.val * (X ^ p).val.val * H.val) =
      trace (conj ((X ^ q).val.val * H.val * (X ^ p).val.val * H.val)) := by
    simpa only [conj, Unitary.conjStarAlgAut_symm_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using
      trace_eq_trace_orthogonal_conj _ U.val U.property
  rw [htrace]
  simp only [map_mul, conj, Unitary.conjStarAlgAut_symm_apply]
  rw [conjugatedPsdPower_eq_diagonalRpow hq X, conjugatedPsdPower_eq_diagonalRpow hp X]

/-- In the eigenbasis of `X`, the Frobenius pairing of its positive power with
`H²` is the trace of the diagonal power matrix times the conjugated square. -/
private theorem powerPairing_eq_diagonalPowerTrace
    {r : ℝ≥0} (hr : 0 < r) (X : 𝕊^n₊)
    (H : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    let hX := (mem_iff_isSymm.mp X.val.property).isHermitian_of_real
    let U := hX.eigenvectorUnitary
    let K := star (U : Matrix (Fin n) (Fin n) ℝ) * H.val * U.val
    ⟪(X ^ r).val, H ^ (2 : ℕ)⟫_F =
      trace (diagonal (fun i ↦ hX.eigenvalues i ^ (r : ℝ)) * K * K) := by
  let hX := (mem_iff_isSymm.mp X.val.property).isHermitian_of_real
  let U := hX.eigenvectorUnitary
  change ⟪(X ^ r).val, H ^ (2 : ℕ)⟫_F = _
  rw [frobeniusInner_eq_trace_mul, Matrix.trace_mul_comm, coe_pow, pow_two, ← Matrix.mul_assoc]
  let conj := (Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) U).symm
  have htrace : trace ((X ^ r).val.val * H.val * H.val) =
      trace (conj ((X ^ r).val.val * H.val * H.val)) := by
    simpa only [conj, Unitary.conjStarAlgAut_symm_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using
      trace_eq_trace_orthogonal_conj _ U.val U.property
  rw [htrace]
  simp only [map_mul, conj, Unitary.conjStarAlgAut_symm_apply]
  rw [conjugatedPsdPower_eq_diagonalRpow hr X]

/-- For positive exponents, diagonalizing `X` reduces the mixed trace inequality
to a comparison of the two weighted sums of squared entries of the conjugated direction. -/
private theorem mixed_nnrpow_trace_le_frobenius_square_of_pos
    {p q : ℝ≥0} (hp : 0 < p) (hq : 0 < q) (X : 𝕊^n₊)
    (H : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    trace (((X ^ p).val.val * H.val * (X ^ q).val.val)ᵀ * H.val) ≤
      ⟪(X ^ (p + q)).val, H ^ (2 : ℕ)⟫_F := by
  let hX := (mem_iff_isSymm.mp X.val.property).isHermitian_of_real
  let U := hX.eigenvectorUnitary
  let K := star (U : Matrix (Fin n) (Fin n) ℝ) * H.val * U.val
  have hK : K.IsSymm := by
    apply Matrix.isHermitian_iff_isSymm.mp
    exact Matrix.isHermitian_conjTranspose_mul_mul U.val
      (mem_iff_isSymm.mp H.property).isHermitian_of_real
  have hlam : ∀ i, 0 ≤ hX.eigenvalues i := X.property.eigenvalues_nonneg
  rw [mixedPowerTrace_eq_diagonalWeightedTrace hp hq X H,
    powerPairing_eq_diagonalPowerTrace (add_pos hp hq) X H]
  change trace (diagonal (fun i ↦ hX.eigenvalues i ^ (q : ℝ)) * K *
      diagonal (fun j ↦ hX.eigenvalues j ^ (p : ℝ)) * K) ≤
    trace (diagonal (fun i ↦ hX.eigenvalues i ^ ((p + q : ℝ≥0) : ℝ)) * K * K)
  rw [trace_diagonal_mul_mul_eq_sum_sq_of_isSymm _ _ _ hK]
  have hpure := trace_diagonal_mul_mul_eq_sum_sq_of_isSymm
    (fun i ↦ hX.eigenvalues i ^ ((p + q : ℝ≥0) : ℝ)) (fun _ ↦ 1) K hK
  simp only [diagonal_one, mul_one] at hpure
  rw [hpure]
  simpa only [mul_one] using sum_mixed_rpow_mul_sq_le (p := p) (q := q) hK hlam

/-- For nonnegative exponents, a positive semidefinite matrix `X` and a real
symmetric matrix `H`, the mixed trace `trace ((X^p H X^q)ᵀ H)` is bounded by the
Frobenius pairing of the combined nonunital power of `X` with `H²`. -/
theorem mixed_nnrpow_trace_le_frobenius_square
    (p q : ℝ≥0) (X : 𝕊^n₊)
    (H : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    trace (((X ^ p).val.val * H.val * (X ^ q).val.val)ᵀ * H.val) ≤
      ⟪(X ^ (p + q)).val, H ^ (2 : ℕ)⟫_F := by
  have hsquare : (H ^ (2 : ℕ)).val.PosSemidef := by
    rw [coe_pow, pow_two]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,
      (mem_iff_isSymm.mp H.property).eq] using Matrix.posSemidef_self_mul_conjTranspose H.val
  have hnonneg : 0 ≤ ⟪(X ^ (p + q)).val, H ^ (2 : ℕ)⟫_F := by
    rw [frobeniusInner_eq_trace_mul]
    exact Matrix.PosSemidef.trace_mul_nonneg hsquare (X ^ (p + q)).property
  have hzero : (X ^ (0 : ℝ≥0)).val.val = 0 := by
    rw [PositiveSemidefiniteCone.coe_pow]
    exact CFC.nnrpow_zero
  rcases eq_zero_or_pos p with rfl | hp
  · simpa only [hzero, zero_mul, transpose_zero, trace_zero] using hnonneg
  rcases eq_zero_or_pos q with rfl | hq
  · simpa only [hzero, mul_zero, transpose_zero, zero_mul, trace_zero] using hnonneg
  exact mixed_nnrpow_trace_le_frobenius_square_of_pos hp hq X H

/-- The Frobenius pairing of a nonnegative real power of a positive semidefinite
matrix with the square of a real symmetric matrix is bounded by the pairing of
the correspondingly indexed Hermitian eigenvalues of the two factors. -/
theorem nnrpow_frobenius_square_le_eigenvalue_pairing
    (r : ℝ≥0) (X : 𝕊^n₊)
    (H : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    ⟪(X ^ r).val, H ^ (2 : ℕ)⟫_F ≤
      ∑ i : Fin n, (mem_iff_isSymm.mp (X ^ r).val.property).isHermitian_of_real.eigenvalues i *
        (mem_iff_isSymm.mp (H ^ (2 : ℕ)).property).isHermitian_of_real.eigenvalues i := by
  rw [frobeniusInner_eq_trace_mul, Matrix.trace_mul_comm]
  let A : symmetricMatrices n :=
    ⟨(X ^ r).val.val, mem_symmetricMatrices_iff.mpr (mem_iff_isSymm.mp (X ^ r).val.property).eq⟩
  let B : symmetricMatrices n :=
    ⟨(H ^ (2 : ℕ)).val, mem_symmetricMatrices_iff.mpr (mem_iff_isSymm.mp (H ^ (2 : ℕ)).property).eq⟩
  exact fan_inequality_trace_le_dotProduct_eigenvalues A B

/-- For nonnegative exponents, the mixed trace `trace ((X^p H X^q)ᵀ H)` is bounded
by the Frobenius pairing of `X^(p+q)` with `H²`, which is in turn bounded by the
pairing of the eigenvalues of those two factors. Here `X` is positive semidefinite,
`H` is real symmetric, and the powers of `X` are nonunital. -/
theorem mixed_nnrpow_trace_le_eigenvalue_pairing
    (p q : ℝ≥0) (X : 𝕊^n₊)
    (H : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    trace (((X ^ p).val.val * H.val * (X ^ q).val.val)ᵀ * H.val) ≤
      ⟪(X ^ (p + q)).val, H ^ (2 : ℕ)⟫_F ∧
    ⟪(X ^ (p + q)).val, H ^ (2 : ℕ)⟫_F ≤
      ∑ i : Fin n,
        (mem_iff_isSymm.mp (X ^ (p + q)).val.property).isHermitian_of_real.eigenvalues i *
          (mem_iff_isSymm.mp (H ^ (2 : ℕ)).property).isHermitian_of_real.eigenvalues i :=
  ⟨mixed_nnrpow_trace_le_frobenius_square p q X H,
    nnrpow_frobenius_square_le_eigenvalue_pairing (p + q) X H⟩

end RealSymmetricMatrixSpace

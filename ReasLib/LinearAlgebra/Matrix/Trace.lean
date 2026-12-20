/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import ReasLib.Analysis.Matrix.Frobenius
import Mathlib.Tactic.Ring

/-!
# Matrix trace

The trace distributes over a two-term linear combination of finite square matrices.
The entrywise trace pairing identities are reexported from `ReasLib.Analysis.Matrix.Frobenius`.
-/

open scoped Matrix

public section

universe u v

namespace Matrix

/-- The trace of a two-term linear combination of finite square matrices over a semiring
is the same linear combination of their traces. -/
theorem trace_smul_add_smul
    {n : Type u} [Fintype n] {R : Type v} [Semiring R]
    (α β : R) (A B : Matrix n n R) :
    trace (α • A + β • B) = α • trace A + β • trace B := by
  rw [trace_add, trace_smul, trace_smul]

/-- The trace of the product of the real outer products `aaᵀ` and `bbᵀ`
is the square of the dot product of `a` and `b`. -/
theorem trace_vecMulVec_mul_vecMulVec_eq_dotProduct_sq {n : ℕ} (a b : Fin n → ℝ) :
    trace (vecMulVec a a * vecMulVec b b) = (a ⬝ᵥ b) ^ 2 := by
  rw [vecMulVec_mul_vecMulVec, trace_vecMulVec, dotProduct_smul, smul_eq_mul, pow_two]

/-- The trace of `diagonal v * K * diagonal w * Kᵀ` is the sum of the squared
entries of the real matrix `K`, weighted independently by its rows and columns. -/
theorem trace_diagonal_mul_mul_transpose_eq_sum_sq
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (v : ι → ℝ) (w : κ → ℝ) (K : Matrix ι κ ℝ) :
    trace (diagonal v * K * diagonal w * Kᵀ) =
      ∑ i, ∑ j, v i * (K i j) ^ (2 : ℕ) * w j := by
  simp only [trace, diag_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_diagonal, diagonal_mul, transpose_apply]
  ring

/-- For a real symmetric matrix `K`, both copies of `K` in the diagonal-weighted
trace contribute the same entry to each squared term. -/
theorem trace_diagonal_mul_mul_eq_sum_sq_of_isSymm
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v w : ι → ℝ) (K : Matrix ι ι ℝ) (hK : K.IsSymm) :
    trace (diagonal v * K * diagonal w * K) =
      ∑ i, ∑ j, v i * (K i j) ^ (2 : ℕ) * w j := by
  simpa only [hK.eq] using trace_diagonal_mul_mul_transpose_eq_sum_sq v w K

/-- Reindexing a square matrix along an equivalence preserves its trace. -/
lemma trace_reindex
    {α β R : Type*} [Fintype α] [Fintype β] [AddCommMonoid R]
    (e : α ≃ β) (M : Matrix α α R) :
    Matrix.trace (Matrix.reindex e e M) = Matrix.trace M := by
  -- Expand the trace and transport the finite sum across the index equivalence.
  unfold Matrix.trace
  classical
  rw [Fintype.sum_equiv e]
  simp [Matrix.reindex_apply]

/-- After complexification, the trace equals the sum of the
eigenvalues counted with multiplicity. -/
theorem trace_ofReal_eq_sum_roots_charpoly_map {n : Type} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) :
    ((Matrix.trace A : ℝ) : ℂ) =
      (A.map (algebraMap ℝ ℂ)).charpoly.roots.sum := by
  change algebraMap ℝ ℂ (Matrix.trace A) = _
  rw [AddMonoidHom.map_trace]
  exact Matrix.trace_eq_sum_roots_charpoly _

end Matrix

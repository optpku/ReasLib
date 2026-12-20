/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, ReasBook Team, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Matrix.Normed

/-!
# Frobenius inner product on real matrices

The rowwise transport to the nested finite-product ℓ² model equips finite
rectangular real matrices with an inner product compatible with the Frobenius norm.
The pairing is the sum of the products of corresponding entries.
-/

open scoped BigOperators Matrix Matrix.Norms.Frobenius

noncomputable section

universe u v

namespace Matrix

/-- View a real matrix in the nested `ℓ²` model, grouping entries by row. -/
@[expose] public def frobeniusToLp {ι : Type u} {κ : Type v} (A : Matrix ι κ ℝ) :
    WithLp 2 (ι → WithLp 2 (κ → ℝ)) :=
  WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun j ↦ A i j

/-- The Frobenius pairing on finite real matrices is the inner product of their images
in the nested finite-product `ℓ²` model. -/
@[expose, instance_reducible] public def frobeniusInner
    {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ] : Inner ℝ (Matrix ι κ ℝ) where
  inner A B := inner ℝ (frobeniusToLp A) (frobeniusToLp B)

/-- Finite real matrices with the Frobenius norm and pairing form a real inner product space. -/
@[expose, instance_reducible] public def frobeniusInnerProductSpace
    {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ] :
    InnerProductSpace ℝ (Matrix ι κ ℝ) := by
  refine
    { toInner := frobeniusInner
      norm_sq_eq_re_inner := ?_
      conj_inner_symm := ?_
      add_left := ?_
      smul_left := ?_ }
  · intro A
    -- Transport the Frobenius norm and pairing to the nested `PiLp 2` model.
    change ‖frobeniusToLp A‖ ^ 2 = RCLike.re (inner ℝ (frobeniusToLp A) (frobeniusToLp A))
    exact norm_sq_eq_re_inner (frobeniusToLp A)
  · intro A B
    -- The transported pairing inherits conjugate symmetry from the nested inner product.
    change star (inner ℝ (frobeniusToLp B) (frobeniusToLp A)) =
        inner ℝ (frobeniusToLp A) (frobeniusToLp B)
    exact inner_conj_symm (frobeniusToLp A) (frobeniusToLp B)
  · intro A B C
    -- The rowwise transport preserves addition.
    simpa [frobeniusToLp] using!
      inner_add_left (frobeniusToLp A) (frobeniusToLp B) (frobeniusToLp C)
  · intro A B r
    -- The rowwise transport preserves scalar multiplication.
    simpa [frobeniusToLp] using!
      inner_smul_left (frobeniusToLp A) (frobeniusToLp B) r

namespace Norms.Frobenius

attribute [scoped instance] Matrix.frobeniusInner
attribute [scoped instance] Matrix.frobeniusInnerProductSpace

end Norms.Frobenius

/-- The Frobenius inner product of two finite real matrices is the sum of their entrywise
products. -/
public theorem frobenius_inner_eq_sum_mul
    {m : Type u} {n : Type v} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    inner ℝ A B = ∑ i, ∑ j, A i j * B i j := by
  change inner ℝ (WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun j ↦ A i j)
      (WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun j ↦ B i j) =
    ∑ i, ∑ j, A i j * B i j
  rw [PiLp.inner_apply]
  have hrow (i : m) :
      inner ℝ (WithLp.toLp 2 fun j ↦ A i j) (WithLp.toLp 2 fun j ↦ B i j) =
        ∑ j, A i j * B i j := by
    simpa [dotProduct, mul_comm] using
      EuclideanSpace.inner_toLp_toLp (fun j ↦ A i j) (fun j ↦ B i j)
  simp [hrow]

end Matrix

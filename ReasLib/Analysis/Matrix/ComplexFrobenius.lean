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
# Frobenius inner product on complex matrices

Finite rectangular complex matrices inherit the inner product of the nested
finite-product ℓ² model. The Frobenius pairing sums the entrywise products
with conjugation on the first matrix.
-/

open scoped BigOperators Matrix.Norms.Frobenius

public section

noncomputable section

universe u v

namespace Matrix

/-- View a finite complex matrix in the nested `WithLp 2` model, grouping its entries by row. -/
@[expose] def frobeniusToLpComplex
    {m : Type u} {n : Type v} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    WithLp 2 (m → WithLp 2 (n → ℂ)) :=
  WithLp.toLp 2 fun i ↦ WithLp.toLp 2 (A i)

namespace Norms.Frobenius

/-- The Frobenius pairing of two finite complex matrices is the inner product of their images
in the nested finite-product ℓ² model. -/
@[expose, instance_reducible] def frobeniusInnerComplex
    {m : Type u} {n : Type v} [Fintype m] [Fintype n] : Inner ℂ (Matrix m n ℂ) where
  inner A B := inner ℂ (frobeniusToLpComplex A) (frobeniusToLpComplex B)

attribute [scoped instance] frobeniusInnerComplex

/-- Finite complex matrices with the Frobenius norm and pairing form a complex inner product
space. -/
scoped instance frobeniusInnerProductSpaceComplex
    {m : Type u} {n : Type v} [Fintype m] [Fintype n] :
    InnerProductSpace ℂ (Matrix m n ℂ) where
  toInner := frobeniusInnerComplex
  norm_sq_eq_re_inner A :=
    -- Transport the Frobenius norm to the nested `PiLp` model.
    norm_sq_eq_re_inner (frobeniusToLpComplex A)
  conj_inner_symm A B :=
    -- Hermitian symmetry is inherited from the ambient `PiLp` inner product.
    inner_conj_symm (frobeniusToLpComplex A) (frobeniusToLpComplex B)
  add_left A B C :=
    -- Additivity is computed in the nested finite-product model.
    inner_add_left (frobeniusToLpComplex A) (frobeniusToLpComplex B) (frobeniusToLpComplex C)
  smul_left A B z :=
    -- Scalar compatibility is inherited from the ambient `PiLp` inner product.
    inner_smul_left (frobeniusToLpComplex A) (frobeniusToLpComplex B) z

end Norms.Frobenius

/-- The Frobenius inner product of two finite complex matrices sums the products of conjugated
entries of the first matrix with the corresponding entries of the second. -/
theorem frobenius_inner_eq_sum_star_mul
    {m : Type u} {n : Type v} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) :
    inner ℂ A B = ∑ i, ∑ j, star (A i j) * B i j := by
  change inner ℂ (WithLp.toLp 2 fun i ↦ WithLp.toLp 2 (A i))
      (WithLp.toLp 2 fun i ↦ WithLp.toLp 2 (B i)) = ∑ i, ∑ j, star (A i j) * B i j
  simp only [PiLp.inner_apply, RCLike.inner_apply', starRingEnd_apply]

end Matrix

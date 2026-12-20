/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul

/-!
# Weighted Gram matrices

The weighted Gram matrix of a finite family of real vectors is the sum of their
rank-one outer products scaled by the corresponding real weights. Each entry is the
weighted sum of products of the two corresponding coordinates.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*, Chapter 7.
-/

public section

noncomputable section

namespace Matrix

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- The weighted Gram matrix of a finite family of vectors in `ℝⁿ` is the sum of the
rank-one outer products `aᵢ aᵢᵀ`, each scaled by its real weight `wᵢ`. -/
@[expose] def weightedGram (a : ι → EuclideanSpace ℝ (Fin n)) (w : ι → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∑ i, w i • Matrix.vecMulVec (a i) (a i)

/-- An entry of a weighted Gram matrix sums the weighted products of the two corresponding
coordinates of each vector in the family. -/
theorem weightedGram_apply (a : ι → EuclideanSpace ℝ (Fin n)) (w : ι → ℝ) (j k : Fin n) :
    weightedGram a w j k = ∑ i, w i * (a i j * a i k) := by
  simp only [weightedGram, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]

end Matrix

/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.LinearAlgebra.Matrix.Stochastic

/-!
# Rectangular column-stochastic matrices

A rectangular real matrix is column stochastic when its entries are nonnegative and each
column sums to one. This condition agrees with Mathlib's column stochasticity in the square
case and ensures that matrix-vector multiplication maps the standard simplex on the column
indices into the standard simplex on the row indices.
-/

open scoped BigOperators Matrix

universe u v

#check (@_root_.Matrix.IsColStochasticRect :
    ∀ {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ], Matrix ι κ ℝ → Prop)

#check (@_root_.Matrix.isColStochasticRect_iff :
    ∀ {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ] (K : Matrix ι κ ℝ),
      K.IsColStochasticRect ↔ (∀ i j, 0 ≤ K i j) ∧ ∀ j, ∑ i, K i j = 1)

#check (@_root_.Matrix.IsColStochasticRect.nonneg :
    ∀ {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ]
      {K : Matrix ι κ ℝ} (_hK : K.IsColStochasticRect) (i : ι) (j : κ), 0 ≤ K i j)

#check (@_root_.Matrix.IsColStochasticRect.sum_col_eq_one :
    ∀ {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ]
      {K : Matrix ι κ ℝ} (_hK : K.IsColStochasticRect) (j : κ), ∑ i, K i j = 1)

#check (@_root_.Matrix.isColStochasticRect_iff_mem_colStochastic :
    ∀ {n : Type u} [Fintype n] [DecidableEq n] (K : Matrix n n ℝ),
      K.IsColStochasticRect ↔ K ∈ Matrix.colStochastic ℝ n)

#check (@_root_.Matrix.IsColStochasticRect.mem_colStochastic :
    ∀ {n : Type u} [Fintype n] [DecidableEq n]
      {K : Matrix n n ℝ} (_hK : K.IsColStochasticRect), K ∈ Matrix.colStochastic ℝ n)

/- vogel | Chap04.Example_4_5_1 | ComputationalMethodsInverseProblems_Vogel_2002.Chap04.Example_4_5_1.RectangularStochastic -/
#check (@_root_.Matrix.IsColStochasticRect.mulVec_mem_stdSimplex :
    ∀ {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ]
      {K : Matrix ι κ ℝ} {f : κ → ℝ} (_hK : K.IsColStochasticRect) (_hf : f ∈ stdSimplex ℝ κ),
      K *ᵥ f ∈ stdSimplex ℝ ι)

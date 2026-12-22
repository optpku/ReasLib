/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.LinearAlgebra.Matrix.Stochastic
public import ReasLib.Probability.ExpectationMaximization
import Mathlib.Basic.ENNReal.BigOperators
public import ReasLib.Analysis.Convex.StandardSimplex

/-!
# Joint laws from a column-stochastic matrix

A prior probability vector `f` on hidden states and a column-stochastic matrix `K`
determine a joint mass function with mass `K i j * f j` at hidden state `j` and
observation `i`. Its observed marginal is the matrix-vector product `K f`. Varying
`f` over the standard simplex gives a family of joint laws whose observed masses
are used by discrete expectation maximization.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 4.
-/

public section

noncomputable section

open scoped BigOperators

namespace Matrix

/-- The total mass of the finite joint law `fun (j, i) ↦ ENNReal.ofReal (K i j * f j)` is `1`
when `K` is column stochastic and `f` lies in the standard simplex. -/
theorem jointPmf_sum_eq_one {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ) (f : Fin n → ℝ)
    (hK : K.IsColStochasticRect) (hf : f ∈ standardSimplex ℝ (Fin n)) :
    ∑ p : Fin n × Fin m, ENNReal.ofReal (K p.2 p.1 * f p.1) = 1 := by
  calc
    ∑ p : Fin n × Fin m, ENNReal.ofReal (K p.2 p.1 * f p.1) =
        ENNReal.ofReal (∑ p : Fin n × Fin m, K p.2 p.1 * f p.1) := by
      symm
      exact ENNReal.ofReal_sum_of_nonneg (s := Finset.univ)
        (f := fun p : Fin n × Fin m ↦ K p.2 p.1 * f p.1)
        (fun p _ ↦ mul_nonneg (hK.nonneg p.2 p.1) (hf.1 p.1))
    _ = ENNReal.ofReal (∑ j, (∑ i, K i j) * f j) := by
      congr 1
      rw [← Finset.univ_product_univ, Finset.sum_product]
      refine Finset.sum_congr rfl ?_
      intro j hj
      simpa using (show ∑ y, K y j * f j = (∑ i, K i j) * f j by
        rw [← Finset.sum_mul])
    _ = ENNReal.ofReal (∑ j, f j) := by
      congr 1
      refine Finset.sum_congr rfl ?_
      intro j hj
      rw [hK.sum_col_eq_one j, one_mul]
    _ = 1 := by
      rw [hf.2, ENNReal.ofReal_one]

/-- The joint law of a hidden state `j` and an observation `i` with mass
`ENNReal.ofReal (K i j * f j)` for a column-stochastic matrix `K` and simplex prior `f`. -/
@[expose]
def jointPmf {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ) (f : Fin n → ℝ)
    (hK : K.IsColStochasticRect) (hf : f ∈ standardSimplex ℝ (Fin n)) : PMF (Fin n × Fin m) :=
  PMF.ofFintype (fun p ↦ ENNReal.ofReal (K p.2 p.1 * f p.1)) (jointPmf_sum_eq_one K f hK hf)

/-- The value of `jointPmf` at `(j, i)` is `ENNReal.ofReal (K i j * f j)`. -/
theorem jointPmf_apply {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ) (f : Fin n → ℝ)
    (hK : K.IsColStochasticRect) (hf : f ∈ standardSimplex ℝ (Fin n)) (j : Fin n) (i : Fin m) :
    jointPmf K f hK hf (j, i) = ENNReal.ofReal (K i j * f j) := by
  rfl

/-- The observed marginal of `jointPmf` is the matrix-vector product `Matrix.mulVec K f`. -/
theorem map_snd_jointPmf_apply {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ) (f : Fin n → ℝ)
    (hK : K.IsColStochasticRect) (hf : f ∈ standardSimplex ℝ (Fin n)) (i : Fin m) :
    PMF.map Prod.snd (jointPmf K f hK hf) i =
      ENNReal.ofReal (Matrix.mulVec K f i) := by
  calc
    PMF.map Prod.snd (jointPmf K f hK hf) i =
        ∑ j, jointPmf K f hK hf (j, i) := by
      rw [← ProbabilityTheory.JointPmf.sndMarginal, ProbabilityTheory.JointPmf.sndMarginal_apply,
        tsum_fintype]
    _ = ∑ j, ENNReal.ofReal (K i j * f j) := by
      simp [jointPmf_apply]
    _ = ENNReal.ofReal (∑ j, K i j * f j) := by
      symm
      exact ENNReal.ofReal_sum_of_nonneg (s := Finset.univ)
        (f := fun j : Fin n ↦ K i j * f j)
        (fun j _ ↦ mul_nonneg (hK.nonneg i j) (hf.1 j))
    _ = ENNReal.ofReal (Matrix.mulVec K f i) := by
      simp [Matrix.mulVec, dotProduct]

/-- The joint laws for a fixed column-stochastic matrix `K`, indexed by the prior
in `standardSimplex ℝ (Fin n)`, form a family for `DiscreteEM`. -/
@[expose]
def jointPmfFamily {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ) (hK : K.IsColStochasticRect) :
    standardSimplex ℝ (Fin n) → PMF (Fin n × Fin m)
  | ⟨f, hf⟩ => jointPmf K f hK hf

/-- `jointPmfFamily` specializes to `jointPmf` at a concrete probability vector. -/
theorem jointPmfFamily_apply {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ)
    (hK : K.IsColStochasticRect) (f : Fin n → ℝ) (hf : f ∈ standardSimplex ℝ (Fin n)) :
    jointPmfFamily K hK ⟨f, hf⟩ = jointPmf K f hK hf := by
  rfl

/-- Specializing `DiscreteEM.observedPmf` to `jointPmfFamily` recovers `Matrix.mulVec K f`. -/
theorem observedPmf_jointPmfFamily_apply {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ)
    (hK : K.IsColStochasticRect) (f : Fin n → ℝ) (hf : f ∈ standardSimplex ℝ (Fin n)) (i : Fin m) :
    DiscreteEM.observedPmf (jointPmfFamily K hK) ⟨f, hf⟩ i =
      ENNReal.ofReal (Matrix.mulVec K f i) := by
  rw [DiscreteEM.observedPmf, jointPmfFamily_apply, ProbabilityTheory.JointPmf.sndMarginal]
  exact map_snd_jointPmf_apply K f hK hf i

/-- If `Matrix.mulVec K f i` is positive, the observed mass at `i` is nonzero,
as required by `DiscreteEM.posteriorPmf`. -/
theorem observedPmf_jointPmfFamily_ne_zero_of_mulVec_pos {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ)
    (hK : K.IsColStochasticRect) (f : Fin n → ℝ) (hf : f ∈ standardSimplex ℝ (Fin n)) (i : Fin m)
    (hi : 0 < Matrix.mulVec K f i) :
    DiscreteEM.observedPmf (jointPmfFamily K hK) ⟨f, hf⟩ i ≠ 0 := by
  rw [observedPmf_jointPmfFamily_apply K hK f hf i]
  exact ENNReal.ofReal_ne_zero_iff.2 hi

end Matrix

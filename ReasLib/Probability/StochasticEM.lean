/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.StochasticJointPMF
public import Mathlib.Order.Filter.Extr
import ReasLib.Analysis.Convex.MulLog
import Mathlib.Tactic.Ring
public import ReasLib.Analysis.Convex.StandardSimplex

/-!
# Expectation–maximization for a stochastic matrix

A column-stochastic matrix specifies the observation law conditional on each
hidden state. At a current hidden-state distribution, the E-step computes
posterior weights by normalizing the joint mass at each observation.
The M-step averages these posteriors using the observed frequencies, giving a
multiplicative update of the current distribution.

The module proves that the update stays in the simplex when the model assigns
positive mass to every observation of positive frequency. With positive model
mass at every observation, the update maximizes the EM Q-function over simplex
candidates positive on the hidden states that receive positive weighted posterior mass.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 4.
-/

public section

namespace Matrix

open scoped BigOperators

/-- The conditional weight `P{X = j | Y = i}` at the simplex iterate `fCurrent` is the
real point mass of `DiscreteEM.posteriorPmf` for the column-stochastic matrix `K`, whose observed
outputs at `fCurrent` are all positive. -/
@[expose]
noncomputable def emPosteriorWeight
    {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ) (hK : K.IsColStochasticRect)
    (fCurrent : Fin n → ℝ) (hfCurrent : fCurrent ∈ standardSimplex ℝ (Fin n))
    (hobsPos : ∀ i, 0 < Matrix.mulVec K fCurrent i)
    (i : Fin m) (j : Fin n) : ℝ :=
  (DiscreteEM.posteriorPmf (Matrix.jointPmfFamily K hK) ⟨fCurrent, hfCurrent⟩ i
      (Matrix.observedPmf_jointPmfFamily_ne_zero_of_mulVec_pos K hK fCurrent hfCurrent i
        (hobsPos i)) j).toReal

/-- The real posterior weight at hidden state `j` and observation `i` is the point mass
of the posterior PMF for the joint family of `K`, converted to a real number. -/
theorem emPosteriorWeight_eq_posteriorPmf
    {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ) (hK : K.IsColStochasticRect)
    (fCurrent : Fin n → ℝ) (hfCurrent : fCurrent ∈ standardSimplex ℝ (Fin n))
    (hobsPos : ∀ i, 0 < Matrix.mulVec K fCurrent i) (i : Fin m) (j : Fin n) :
    emPosteriorWeight K hK fCurrent hfCurrent hobsPos i j =
      (DiscreteEM.posteriorPmf (Matrix.jointPmfFamily K hK) ⟨fCurrent, hfCurrent⟩ i
        (Matrix.observedPmf_jointPmfFamily_ne_zero_of_mulVec_pos K hK fCurrent hfCurrent i
          (hobsPos i)) j).toReal := by
  rfl

/-- The real posterior weight is the joint mass `K i j * fCurrent j` divided by the
observed mass `∑ l, K i l * fCurrent l`. -/
theorem emPosteriorWeight_eq_div
    {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ) (hK : K.IsColStochasticRect)
    (fCurrent : Fin n → ℝ) (hfCurrent : fCurrent ∈ standardSimplex ℝ (Fin n))
    (hobsPos : ∀ i, 0 < Matrix.mulVec K fCurrent i)
    (i : Fin m) (j : Fin n) :
    emPosteriorWeight K hK fCurrent hfCurrent hobsPos i j =
      K i j * fCurrent j / ∑ l, K i l * fCurrent l := by
  rw [emPosteriorWeight_eq_posteriorPmf, DiscreteEM.posteriorPmf_apply, Matrix.jointPmfFamily_apply,
    Matrix.jointPmf_apply, Matrix.observedPmf_jointPmfFamily_apply]
  have hJointNonneg : 0 ≤ K i j * fCurrent j :=
    mul_nonneg (hK.nonneg i j) (hfCurrent.1 j)
  have hObservedNonneg : 0 ≤ Matrix.mulVec K fCurrent i :=
    le_of_lt (hobsPos i)
  rw [ENNReal.toReal_div, ENNReal.toReal_ofReal hJointNonneg, ENNReal.toReal_ofReal hObservedNonneg]
  simp [Matrix.mulVec, dotProduct]

/-- The multiplicative EM update scales each coordinate `fCurrent j` by the sum of
`K i j * (g i / Matrix.mulVec K fCurrent i)` over observations `i`. It uses total real division
and is defined for arbitrary real matrices and vectors. -/
@[expose]
noncomputable def emUpdate
    {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ) (g : Fin m → ℝ) (fCurrent : Fin n → ℝ) :
    Fin n → ℝ :=
  fun j ↦ fCurrent j * ∑ i, K i j * (g i / Matrix.mulVec K fCurrent i)

/-- The M-step coordinate at `j` is `fCurrent j` times the sum over observations `i`
of `K i j` multiplied by `g i` divided by the row sum `∑ l, K i l * fCurrent l`. -/
theorem emUpdate_apply
    {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ) (g : Fin m → ℝ) (fCurrent : Fin n → ℝ)
    (j : Fin n) :
    emUpdate K g fCurrent j =
      fCurrent j * ∑ i, K i j * (g i / ∑ l, K i l * fCurrent l) := by
  simp [emUpdate, Matrix.mulVec, dotProduct]

/-- The E-step objective for the joint family of a column-stochastic matrix `K` is
`r` times the sum of the single-observation `DiscreteEM.qFunction` values weighted by `g`.
The simplex point `f` supplies the candidate and `fCurrent`, with positive observed outputs,
supplies the posterior. -/
@[expose]
noncomputable def emQFunction
    {m n : ℕ} (r : ℕ) (K : Matrix (Fin m) (Fin n) ℝ) (hK : K.IsColStochasticRect)
    (g : Fin m → ℝ) (f : Fin n → ℝ) (hf : f ∈ standardSimplex ℝ (Fin n))
    (fCurrent : Fin n → ℝ) (hfCurrent : fCurrent ∈ standardSimplex ℝ (Fin n))
    (hobsPos : ∀ i, 0 < Matrix.mulVec K fCurrent i) : ℝ :=
  (r : ℝ) * ∑ i, g i *
    DiscreteEM.qFunction (Matrix.jointPmfFamily K hK) ⟨f, hf⟩ ⟨fCurrent, hfCurrent⟩ i
      (Matrix.observedPmf_jointPmfFamily_ne_zero_of_mulVec_pos K hK fCurrent hfCurrent i
        (hobsPos i))

/-- The matrix Q-function equals the sum of the single-observation discrete EM
functionals for `Matrix.jointPmfFamily K hK`, weighted by `g` and scaled by `r`. -/
theorem emQFunction_eq_sum
    {m n : ℕ} (r : ℕ) (K : Matrix (Fin m) (Fin n) ℝ) (hK : K.IsColStochasticRect)
    (g : Fin m → ℝ) (f : Fin n → ℝ) (hf : f ∈ standardSimplex ℝ (Fin n))
    (fCurrent : Fin n → ℝ) (hfCurrent : fCurrent ∈ standardSimplex ℝ (Fin n))
    (hobsPos : ∀ i, 0 < Matrix.mulVec K fCurrent i) :
    emQFunction r K hK g f hf fCurrent hfCurrent hobsPos =
      (r : ℝ) * ∑ i, g i *
        DiscreteEM.qFunction (Matrix.jointPmfFamily K hK) ⟨f, hf⟩ ⟨fCurrent, hfCurrent⟩ i
          (Matrix.observedPmf_jointPmfFamily_ne_zero_of_mulVec_pos K hK fCurrent hfCurrent i
            (hobsPos i)) := by
  simp [emQFunction]

/-- The matrix Q-function is the posterior-weighted double sum of `log (K i j)`
plus `log (f j)`, with observation weights `g` and scale `r`. The weights are nonnegative,
and both log arguments are positive wherever the observation weight and posterior mass are
positive. -/
theorem emQFunction_eq_weightedPosteriorSum
    {m n : ℕ} (r : ℕ) (K : Matrix (Fin m) (Fin n) ℝ) (hK : K.IsColStochasticRect)
    (g : Fin m → ℝ) (f : Fin n → ℝ) (hf : f ∈ standardSimplex ℝ (Fin n))
    (fCurrent : Fin n → ℝ) (hfCurrent : fCurrent ∈ standardSimplex ℝ (Fin n))
    (hobsPos : ∀ i, 0 < Matrix.mulVec K fCurrent i)
    (hgNonneg : ∀ i, 0 ≤ g i)
    (hlog : ∀ i j, 0 < g i → 0 < emPosteriorWeight K hK fCurrent hfCurrent hobsPos i j →
      0 < K i j ∧ 0 < f j) :
    emQFunction r K hK g f hf fCurrent hfCurrent hobsPos =
      ∑ i, ∑ j,
        (r : ℝ) * g i * (Real.log (K i j) + Real.log (f j)) *
          emPosteriorWeight K hK fCurrent hfCurrent hobsPos i j := by
  calc
    emQFunction r K hK g f hf fCurrent hfCurrent hobsPos =
        (r : ℝ) * ∑ i, g i * ∑ j,
          emPosteriorWeight K hK fCurrent hfCurrent hobsPos i j *
            Real.log (K i j * f j) := by
      rw [emQFunction_eq_sum]
      refine congrArg ((r : ℝ) * ·) ?_
      refine Finset.sum_congr rfl ?_
      intro i hi
      congr 1
      rw [DiscreteEM.qFunction_def]
      refine Finset.sum_congr rfl ?_
      intro j hj
      rw [DiscreteEM.completeLogLikelihood_def,
        ← emPosteriorWeight_eq_posteriorPmf K hK fCurrent hfCurrent hobsPos i j,
        Matrix.jointPmfFamily_apply, Matrix.jointPmf_apply]
      have hMassNonneg : 0 ≤ K i j * f j :=
        mul_nonneg (hK.nonneg i j) (hf.1 j)
      rw [ENNReal.toReal_ofReal hMassNonneg]
    _ = ∑ i, ∑ j,
          (r : ℝ) * g i * (Real.log (K i j) + Real.log (f j)) *
            emPosteriorWeight K hK fCurrent hfCurrent hobsPos i j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j hj
      by_cases hgiZero : g i = 0
      · simp [hgiZero]
      · by_cases hpostZero :
          emPosteriorWeight K hK fCurrent hfCurrent hobsPos i j = 0
        · simp [hpostZero]
        · have hgiPos : 0 < g i :=
            lt_of_le_of_ne (hgNonneg i) (Ne.symm hgiZero)
          have hpostNonneg :
              0 ≤ emPosteriorWeight K hK fCurrent hfCurrent hobsPos i j := by
            rw [emPosteriorWeight_eq_posteriorPmf]
            exact ENNReal.toReal_nonneg
          have hpostPos :
              0 < emPosteriorWeight K hK fCurrent hfCurrent hobsPos i j :=
            lt_of_le_of_ne hpostNonneg (Ne.symm hpostZero)
          obtain ⟨hKPos, hfPos⟩ := hlog i j hgiPos hpostPos
          rw [Real.log_mul hKPos.ne' hfPos.ne']
          ring

/-- The multiplicative EM update stays in the standard simplex for a column-stochastic
matrix and simplex vectors `g` and `fCurrent`, provided the model output is positive wherever
the observation weight `g` is positive. -/
theorem emUpdate_mem_stdSimplex
    {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ) (g : Fin m → ℝ) (fCurrent : Fin n → ℝ)
    (hK : K.IsColStochasticRect) (hg : g ∈ standardSimplex ℝ (Fin m))
    (hfCurrent : fCurrent ∈ standardSimplex ℝ (Fin n))
    (hmodelSupport : ∀ i, 0 < g i → 0 < Matrix.mulVec K fCurrent i) :
    Matrix.emUpdate K g fCurrent ∈ standardSimplex ℝ (Fin n) := by
  have hmodelSimplex : Matrix.mulVec K fCurrent ∈ standardSimplex ℝ (Fin m) :=
    Matrix.IsColStochasticRect.mulVec_mem_stdSimplex hK hfCurrent
  refine ⟨?_, ?_⟩
  · intro j
    -- Each update coordinate is a product of two nonnegative factors.
    rw [show Matrix.emUpdate K g fCurrent j =
      fCurrent j * ∑ i, K i j * (g i / Matrix.mulVec K fCurrent i) by
      simpa [Matrix.mulVec, dotProduct] using Matrix.emUpdate_apply K g fCurrent j]
    refine mul_nonneg (hfCurrent.1 j) ?_
    refine Finset.sum_nonneg ?_
    intro i hi
    refine mul_nonneg (hK.nonneg i j) ?_
    exact div_nonneg (hg.1 i) (hmodelSimplex.1 i)
  · -- Commute the finite sums and collapse each row contribution back to `g i`.
    calc
      ∑ j, Matrix.emUpdate K g fCurrent j
          = ∑ j, fCurrent j * ∑ i, K i j * (g i / Matrix.mulVec K fCurrent i) := by
              refine Finset.sum_congr rfl ?_
              intro j hj
              simpa [Matrix.mulVec, dotProduct] using Matrix.emUpdate_apply K g fCurrent j
      _ = ∑ j, ∑ i, fCurrent j * (K i j * (g i / Matrix.mulVec K fCurrent i)) := by
              refine Finset.sum_congr rfl ?_
              intro j hj
              rw [Finset.mul_sum]
      _ = ∑ i, ∑ j, fCurrent j * (K i j * (g i / Matrix.mulVec K fCurrent i)) := by
              rw [Finset.sum_comm]
      _ = ∑ i, (g i / Matrix.mulVec K fCurrent i) * ∑ j, K i j * fCurrent j := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              calc
                ∑ j, fCurrent j * (K i j * (g i / Matrix.mulVec K fCurrent i))
                    = ∑ j, (g i / Matrix.mulVec K fCurrent i) * (K i j * fCurrent j) := by
                        refine Finset.sum_congr rfl ?_
                        intro j hj
                        ring
                _ = (g i / Matrix.mulVec K fCurrent i) * ∑ j, K i j * fCurrent j := by
                        rw [Finset.mul_sum]
      _ = ∑ i, (g i / Matrix.mulVec K fCurrent i) * Matrix.mulVec K fCurrent i := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              simp [Matrix.mulVec, dotProduct]
      _ = ∑ i, g i := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              by_cases hgi : g i = 0
              · simp [hgi]
              · have hgi_pos : 0 < g i := lt_of_le_of_ne (hg.1 i) (by simpa [eq_comm] using hgi)
                have hden_pos : 0 < Matrix.mulVec K fCurrent i := hmodelSupport i hgi_pos
                rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hden_pos.ne', mul_one]
      _ = 1 := hg.2

/-- Each EM update coordinate is the observation-weighted sum of the corresponding
posterior quotients at the current iterate. The formula uses total real division. -/
lemma emUpdate_apply_eq_sum_posteriorQuotient
    {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ) (g : Fin m → ℝ) (fCurrent : Fin n → ℝ)
    (j : Fin n) :
    Matrix.emUpdate K g fCurrent j =
      ∑ i, g i * (K i j * fCurrent j / Matrix.mulVec K fCurrent i) := by
  -- Expand the update and commute the scalar factors into the coefficient form used below.
  calc
    Matrix.emUpdate K g fCurrent j
        = fCurrent j * ∑ i, K i j * (g i / Matrix.mulVec K fCurrent i) := by
            simpa [Matrix.mulVec, dotProduct] using Matrix.emUpdate_apply K g fCurrent j
    _ = ∑ i, fCurrent j * (K i j * (g i / Matrix.mulVec K fCurrent i)) := by
            rw [Finset.mul_sum]
    _ = ∑ i, g i * (K i j * fCurrent j / Matrix.mulVec K fCurrent i) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            rw [div_eq_mul_inv, div_eq_mul_inv]
            ring

/-- For a column-stochastic matrix and simplex observation and current vectors, a positive
EM update coordinate has a positive observation weight and posterior quotient at some row.
Thus a candidate that is positive on all such contributions is positive at that coordinate. -/
private lemma candidatePos_of_emUpdatePos
    {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ) (g : Fin m → ℝ)
    (fCurrent : Fin n → ℝ) (f : Fin n → ℝ) (hK : K.IsColStochasticRect)
    (hg : g ∈ standardSimplex ℝ (Fin m)) (hfCurrent : fCurrent ∈ standardSimplex ℝ (Fin n))
    (hlogCandidate : ∀ i j, 0 < g i →
      0 < K i j * fCurrent j / Matrix.mulVec K fCurrent i → 0 < f j)
    {j : Fin n} :
    0 < Matrix.emUpdate K g fCurrent j → 0 < f j := by
  intro huj
  have hmodelSimplex : Matrix.mulVec K fCurrent ∈ standardSimplex ℝ (Fin m) :=
    Matrix.IsColStochasticRect.mulVec_mem_stdSimplex hK hfCurrent
  have hsum_pos :
      0 < ∑ i, g i * (K i j * fCurrent j / Matrix.mulVec K fCurrent i) := by
    simpa [emUpdate_apply_eq_sum_posteriorQuotient K g fCurrent j] using huj
  have hsummand_nonneg :
      ∀ i, 0 ≤ g i * (K i j * fCurrent j / Matrix.mulVec K fCurrent i) := by
    intro i
    refine mul_nonneg (hg.1 i) ?_
    exact div_nonneg (mul_nonneg (hK.nonneg i j) (hfCurrent.1 j)) (hmodelSimplex.1 i)
  obtain ⟨i, hi_mem, hsummand_ne⟩ :=
    Finset.exists_ne_zero_of_sum_ne_zero
      (s := Finset.univ)
      (f := fun i ↦ g i * (K i j * fCurrent j / Matrix.mulVec K fCurrent i))
      (by exact ne_of_gt hsum_pos)
  have hsummand_pos :
      0 < g i * (K i j * fCurrent j / Matrix.mulVec K fCurrent i) :=
    lt_of_le_of_ne (hsummand_nonneg i) (by simpa [eq_comm] using hsummand_ne)
  have hquot_nonneg : 0 ≤ K i j * fCurrent j / Matrix.mulVec K fCurrent i :=
    div_nonneg (mul_nonneg (hK.nonneg i j) (hfCurrent.1 j)) (hmodelSimplex.1 i)
  have hgi_ne : g i ≠ 0 := by
    intro hzero
    exact hsummand_ne (by simp [hzero])
  have hgi_pos : 0 < g i := lt_of_le_of_ne (hg.1 i) (by simpa [eq_comm] using hgi_ne)
  have hquot_ne : K i j * fCurrent j / Matrix.mulVec K fCurrent i ≠ 0 := by
    intro hzero
    exact hsummand_ne (by simp [hzero])
  have hquot_pos : 0 < K i j * fCurrent j / Matrix.mulVec K fCurrent i :=
    lt_of_le_of_ne hquot_nonneg (by simpa [eq_comm] using hquot_ne)
  -- Feed the positive posterior witness back into the candidate positivity hypothesis.
  exact hlogCandidate i j hgi_pos hquot_pos

/-- The posterior-quotient objective splits into a log-matrix term independent of `x` and
the sample count times the weighted log sum of `x` with weights `emUpdate K g fCurrent`. -/
private lemma posteriorQuotientObjective_eq_const_add_weightedLog
    {m n : ℕ} (r : ℕ) (K : Matrix (Fin m) (Fin n) ℝ) (g : Fin m → ℝ)
    (fCurrent x : Fin n → ℝ) :
    ∑ i, ∑ j,
        (r : ℝ) * g i * (Real.log (K i j) + Real.log (x j)) *
          (K i j * fCurrent j / Matrix.mulVec K fCurrent i) =
      (∑ i, ∑ j,
        (r : ℝ) * g i * Real.log (K i j) *
          (K i j * fCurrent j / Matrix.mulVec K fCurrent i)) +
      (r : ℝ) * ∑ j, Matrix.emUpdate K g fCurrent j * Real.log (x j) := by
  let w : Fin m → Fin n → ℝ :=
    fun i j ↦ K i j * fCurrent j / Matrix.mulVec K fCurrent i
  -- Separate the `log K` contribution from the `log x` contribution.
  calc
    ∑ i, ∑ j,
        (r : ℝ) * g i * (Real.log (K i j) + Real.log (x j)) * w i j
        =
      ∑ i, ∑ j,
        ((r : ℝ) * g i * Real.log (K i j) * w i j +
          (r : ℝ) * g i * Real.log (x j) * w i j) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            refine Finset.sum_congr rfl ?_
            intro j hj
            simp [w]
            ring
    _ =
      (∑ i, ∑ j, (r : ℝ) * g i * Real.log (K i j) * w i j) +
        ∑ i, ∑ j, (r : ℝ) * g i * Real.log (x j) * w i j := by
          simp_rw [Finset.sum_add_distrib]
    _ =
      (∑ i, ∑ j, (r : ℝ) * g i * Real.log (K i j) * w i j) +
        (r : ℝ) * ∑ j, Matrix.emUpdate K g fCurrent j * Real.log (x j) := by
          congr 1
          calc
            ∑ i, ∑ j, (r : ℝ) * g i * Real.log (x j) * w i j
                = ∑ j, ∑ i, (r : ℝ) * g i * Real.log (x j) * w i j := by
                    rw [Finset.sum_comm]
            _ = ∑ j, ((r : ℝ) * ∑ i, g i * w i j) * Real.log (x j) := by
                    refine Finset.sum_congr rfl ?_
                    intro j hj
                    calc
                      ∑ i, (r : ℝ) * g i * Real.log (x j) * w i j
                          = ∑ i, ((r : ℝ) * (g i * w i j)) * Real.log (x j) := by
                              refine Finset.sum_congr rfl ?_
                              intro i hi
                              ring
                      _ = (∑ i, (r : ℝ) * (g i * w i j)) * Real.log (x j) := by
                              rw [Finset.sum_mul]
                      _ = ((r : ℝ) * ∑ i, g i * w i j) * Real.log (x j) := by
                              rw [Finset.mul_sum]
            _ = ∑ j, ((r : ℝ) * Matrix.emUpdate K g fCurrent j) * Real.log (x j) := by
                    refine Finset.sum_congr rfl ?_
                    intro j hj
                    rw [emUpdate_apply_eq_sum_posteriorQuotient]
            _ = (r : ℝ) * ∑ j, Matrix.emUpdate K g fCurrent j * Real.log (x j) := by
                    calc
                      ∑ j, (r : ℝ) * Matrix.emUpdate K g fCurrent j * Real.log (x j)
                          = ∑ j, (r : ℝ) * (Matrix.emUpdate K g fCurrent j * Real.log (x j)) := by
                              refine Finset.sum_congr rfl ?_
                              intro j hj
                              ring
                      _ = (r : ℝ) * ∑ j, Matrix.emUpdate K g fCurrent j * Real.log (x j) := by
                              rw [Finset.mul_sum]
    _ =
      (∑ i, ∑ j,
        (r : ℝ) * g i * Real.log (K i j) *
          (K i j * fCurrent j / Matrix.mulVec K fCurrent i)) +
      (r : ℝ) * ∑ j, Matrix.emUpdate K g fCurrent j * Real.log (x j) := by
          simp [w]

/-- The EM update maximizes the posterior-quotient weighted log objective for a column-stochastic
matrix and simplex vectors `g` and `fCurrent`. The model output must be positive on the
positive support of `g`. The comparison candidate has mass one and nonnegative coordinates,
with positive coordinates wherever both the observation weight and current posterior quotient
are positive. -/
theorem emUpdate_maximizes_weightedPosteriorQuotientSum
    {m n : ℕ} (r : ℕ) (K : Matrix (Fin m) (Fin n) ℝ) (g : Fin m → ℝ)
    (fCurrent : Fin n → ℝ) (f : Fin n → ℝ) (hK : K.IsColStochasticRect)
    (hg : g ∈ standardSimplex ℝ (Fin m)) (hfCurrent : fCurrent ∈ standardSimplex ℝ (Fin n))
    (hmodelSupport : ∀ i, 0 < g i → 0 < Matrix.mulVec K fCurrent i)
    (hEq : ∑ j, f j = 1)
    (hfNonneg : ∀ j, 0 ≤ f j)
    (hlogCandidate : ∀ i j, 0 < g i →
      0 < K i j * fCurrent j / Matrix.mulVec K fCurrent i → 0 < f j) :
    ∑ i, ∑ j,
        (r : ℝ) * g i * (Real.log (K i j) + Real.log (f j)) *
          (K i j * fCurrent j / Matrix.mulVec K fCurrent i) ≤
      ∑ i, ∑ j,
        (r : ℝ) * g i * (Real.log (K i j) + Real.log (Matrix.emUpdate K g fCurrent j)) *
          (K i j * fCurrent j / Matrix.mulVec K fCurrent i) := by
  let u : Fin n → ℝ := Matrix.emUpdate K g fCurrent
  let base : ℝ :=
    ∑ i, ∑ j,
      (r : ℝ) * g i * Real.log (K i j) *
        (K i j * fCurrent j / Matrix.mulVec K fCurrent i)
  have hu : u ∈ standardSimplex ℝ (Fin n) :=
    emUpdate_mem_stdSimplex K g fCurrent hK hg hfCurrent hmodelSupport
  have hf : f ∈ standardSimplex ℝ (Fin n) := ⟨hfNonneg, hEq⟩
  have hcandidate_pos : ∀ j, 0 < u j → 0 < f j := by
    intro j huj
    -- Positive update support produces the candidate positivity required by the entropy bound.
    simpa [u] using
      candidatePos_of_emUpdatePos K g fCurrent f hK hg hfCurrent
        hlogCandidate (j := j) huj
  have hweightedLog :
      ∑ j, u j * Real.log (f j) ≤ ∑ j, u j * Real.log (u j) :=
    Real.sum_mul_log_le_sum_mul_log_self u f hu.1 hf.1 (hu.2.trans hf.2.symm) hcandidate_pos
  have hr_nonneg : 0 ≤ (r : ℝ) := by
    exact_mod_cast Nat.zero_le r
  have hscaled :
      (r : ℝ) * ∑ j, u j * Real.log (f j) ≤
        (r : ℝ) * ∑ j, u j * Real.log (u j) :=
    mul_le_mul_of_nonneg_left hweightedLog hr_nonneg
  -- The log-matrix term cancels in the comparison of the two weighted log sums.
  calc
    ∑ i, ∑ j,
        (r : ℝ) * g i * (Real.log (K i j) + Real.log (f j)) *
          (K i j * fCurrent j / Matrix.mulVec K fCurrent i)
        = base + (r : ℝ) * ∑ j, u j * Real.log (f j) := by
            simpa [u, base] using
              posteriorQuotientObjective_eq_const_add_weightedLog r K g fCurrent f
    _ ≤ base + (r : ℝ) * ∑ j, u j * Real.log (u j) := by
            simpa [add_comm, add_left_comm, add_assoc] using add_le_add_left hscaled base
    _ = ∑ i, ∑ j,
          (r : ℝ) * g i * (Real.log (K i j) + Real.log (Matrix.emUpdate K g fCurrent j)) *
            (K i j * fCurrent j / Matrix.mulVec K fCurrent i) := by
            simpa [u, base] using
              (posteriorQuotientObjective_eq_const_add_weightedLog r K g fCurrent u).symm

/-- For a column-stochastic matrix and simplex vectors `g` and `fCurrent`, with positive model
output at every observation, the EM update maximizes the matrix Q-function on simplex candidates
that are positive wherever both the observation weight and current posterior quotient are positive. -/
theorem emUpdate_isMaxOn_emQFunction
    {m n : ℕ} (r : ℕ) (K : Matrix (Fin m) (Fin n) ℝ) (g : Fin m → ℝ)
    (fCurrent : Fin n → ℝ) (hK : K.IsColStochasticRect) (hg : g ∈ standardSimplex ℝ (Fin m))
    (hfCurrent : fCurrent ∈ standardSimplex ℝ (Fin n))
    (hobsPos : ∀ i, 0 < Matrix.mulVec K fCurrent i) :
    IsMaxOn
      (fun f : standardSimplex ℝ (Fin n) ↦
        Matrix.emQFunction r K hK g f f.2 fCurrent hfCurrent hobsPos)
      {f | ∀ i j, 0 < g i →
        0 < K i j * fCurrent j / Matrix.mulVec K fCurrent i → 0 < f j}
      ⟨Matrix.emUpdate K g fCurrent,
        emUpdate_mem_stdSimplex K g fCurrent hK hg hfCurrent
          (fun i _ ↦ hobsPos i)⟩ := by
  rw [isMaxOn_iff]
  intro f hfSupport
  have hu :
      Matrix.emUpdate K g fCurrent ∈ standardSimplex ℝ (Fin n) :=
    emUpdate_mem_stdSimplex K g fCurrent hK hg hfCurrent (fun i _ ↦ hobsPos i)
  let uMax : standardSimplex ℝ (Fin n) := ⟨Matrix.emUpdate K g fCurrent, hu⟩
  have hcandidateLog :
      ∀ i j, 0 < g i →
        0 < Matrix.emPosteriorWeight K hK fCurrent hfCurrent hobsPos i j →
          0 < K i j ∧ 0 < f j := by
    intro i j hgi hpost
    have hquot :
        0 < K i j * fCurrent j / Matrix.mulVec K fCurrent i := by
      simpa [Matrix.emPosteriorWeight_eq_div K hK fCurrent hfCurrent hobsPos i j, Matrix.mulVec, dotProduct]
        using hpost
    have hprodPos : 0 < K i j * fCurrent j :=
      (div_pos_iff_of_pos_right (hobsPos i)).mp hquot
    -- Positive posterior weight forces a positive kernel coefficient on that support.
    have hKPos : 0 < K i j :=
      pos_of_mul_pos_left hprodPos (hfCurrent.1 j)
    exact ⟨hKPos, hfSupport i j hgi hquot⟩
  have hemUpdateLog :
      ∀ i j, 0 < g i →
        0 < Matrix.emPosteriorWeight K hK fCurrent hfCurrent hobsPos i j →
          0 < K i j ∧ 0 < Matrix.emUpdate K g fCurrent j := by
    intro i j hgi hpost
    have hquot :
        0 < K i j * fCurrent j / Matrix.mulVec K fCurrent i := by
      simpa [Matrix.emPosteriorWeight_eq_div K hK fCurrent hfCurrent hobsPos i j, Matrix.mulVec, dotProduct]
        using hpost
    have hprodPos : 0 < K i j * fCurrent j :=
      (div_pos_iff_of_pos_right (hobsPos i)).mp hquot
    have hKPos : 0 < K i j :=
      pos_of_mul_pos_left hprodPos (hfCurrent.1 j)
    have hsummandPos :
        0 < g i * (K i j * fCurrent j / Matrix.mulVec K fCurrent i) :=
      mul_pos hgi hquot
    have hsummandNonneg :
        ∀ i', 0 ≤ g i' * (K i' j * fCurrent j / Matrix.mulVec K fCurrent i') := by
      intro i'
      refine mul_nonneg (hg.1 i') ?_
      exact div_nonneg (mul_nonneg (hK.nonneg i' j) (hfCurrent.1 j)) (le_of_lt (hobsPos i'))
    have hsumPos :
        0 < ∑ i', g i' * (K i' j * fCurrent j / Matrix.mulVec K fCurrent i') := by
      have hsingleLe :
          g i * (K i j * fCurrent j / Matrix.mulVec K fCurrent i) ≤
            ∑ i', g i' * (K i' j * fCurrent j / Matrix.mulVec K fCurrent i') := by
        simpa using
          (Finset.single_le_sum
            (s := Finset.univ)
            (f := fun i' ↦ g i' * (K i' j * fCurrent j / Matrix.mulVec K fCurrent i'))
            (fun i' _ ↦ hsummandNonneg i')
            (Finset.mem_univ i))
      exact lt_of_lt_of_le hsummandPos hsingleLe
    -- The positive posterior-support witness contributes a positive term to the update sum.
    have hUpdatePos : 0 < Matrix.emUpdate K g fCurrent j := by
      simpa [emUpdate_apply_eq_sum_posteriorQuotient K g fCurrent j] using hsumPos
    exact ⟨hKPos, hUpdatePos⟩
  have hmain :
      ∑ i, ∑ j,
          (r : ℝ) * g i * (Real.log (K i j) + Real.log (f j)) *
            (K i j * fCurrent j / Matrix.mulVec K fCurrent i) ≤
        ∑ i, ∑ j,
          (r : ℝ) * g i * (Real.log (K i j) + Real.log (Matrix.emUpdate K g fCurrent j)) *
            (K i j * fCurrent j / Matrix.mulVec K fCurrent i) := by
    exact emUpdate_maximizes_weightedPosteriorQuotientSum r K g fCurrent f hK hg hfCurrent
      (fun i _ ↦ hobsPos i) f.2.2 f.2.1 hfSupport
  have hleft :
      Matrix.emQFunction r K hK g f f.2 fCurrent hfCurrent hobsPos =
        ∑ i, ∑ j,
          (r : ℝ) * g i * (Real.log (K i j) + Real.log (f j)) *
            (K i j * fCurrent j / Matrix.mulVec K fCurrent i) := by
    simpa [Matrix.emPosteriorWeight_eq_div K hK fCurrent hfCurrent hobsPos, Matrix.mulVec, dotProduct] using
      Matrix.emQFunction_eq_weightedPosteriorSum r K hK g f f.2 fCurrent hfCurrent hobsPos hg.1 hcandidateLog
  have hright :
      Matrix.emQFunction r K hK g uMax uMax.2 fCurrent hfCurrent hobsPos =
        ∑ i, ∑ j,
          (r : ℝ) * g i * (Real.log (K i j) + Real.log (uMax j)) *
            (K i j * fCurrent j / Matrix.mulVec K fCurrent i) := by
    simpa [Matrix.emPosteriorWeight_eq_div K hK fCurrent hfCurrent hobsPos, Matrix.mulVec, dotProduct]
      using
      Matrix.emQFunction_eq_weightedPosteriorSum r K hK g uMax uMax.2
        fCurrent hfCurrent hobsPos hg.1 hemUpdateLog
  have hrightRaw :
      Matrix.emQFunction r K hK g uMax uMax.2 fCurrent hfCurrent hobsPos =
        ∑ i, ∑ j,
          (r : ℝ) * g i * (Real.log (K i j) + Real.log (Matrix.emUpdate K g fCurrent j)) *
            (K i j * fCurrent j / Matrix.mulVec K fCurrent i) := by
    calc
      Matrix.emQFunction r K hK g uMax uMax.2 fCurrent hfCurrent hobsPos
          = ∑ i, ∑ j,
              (r : ℝ) * g i * (Real.log (K i j) + Real.log (uMax j)) *
                (K i j * fCurrent j / Matrix.mulVec K fCurrent i) := hright
      _ = ∑ i, ∑ j,
            (r : ℝ) * g i * (Real.log (K i j) + Real.log (Matrix.emUpdate K g fCurrent j)) *
              (K i j * fCurrent j / Matrix.mulVec K fCurrent i) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            refine Finset.sum_congr rfl ?_
            intro j hj
            have huMax_apply : uMax j = Matrix.emUpdate K g fCurrent j := by
              rfl
            rw [huMax_apply]
  have hgoal :
      Matrix.emQFunction r K hK g f f.2 fCurrent hfCurrent hobsPos ≤
        Matrix.emQFunction r K hK g uMax uMax.2 fCurrent hfCurrent hobsPos := by
    calc
      Matrix.emQFunction r K hK g f f.2 fCurrent hfCurrent hobsPos
          = ∑ i, ∑ j,
              (r : ℝ) * g i * (Real.log (K i j) + Real.log (f j)) *
                (K i j * fCurrent j / Matrix.mulVec K fCurrent i) := hleft
      _ ≤ ∑ i, ∑ j,
            (r : ℝ) * g i * (Real.log (K i j) + Real.log (Matrix.emUpdate K g fCurrent j)) *
              (K i j * fCurrent j / Matrix.mulVec K fCurrent i) := hmain
      _ = Matrix.emQFunction r K hK g uMax uMax.2 fCurrent hfCurrent hobsPos :=
            hrightRaw.symm
  simpa [uMax, hu] using hgoal

end Matrix

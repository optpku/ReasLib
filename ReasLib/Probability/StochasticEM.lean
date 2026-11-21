module

public import ReasLib.Probability.StochasticJointPMF
import Mathlib.Tactic.Ring

public section

namespace Matrix

open scoped BigOperators

/-- The conditional weight `P{X = j | Y = i}` at the simplex iterate `fCurrent` is the
real point mass of `DiscreteEM.posteriorPmf` for the column-stochastic matrix `K`, whose observed
outputs at `fCurrent` are all positive. -/
@[expose]
noncomputable def emPosteriorWeight
    {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ) (hK : K.IsColStochasticRect)
    (fCurrent : Fin n → ℝ) (hfCurrent : fCurrent ∈ stdSimplex ℝ (Fin n))
    (hobsPos : ∀ i, 0 < Matrix.mulVec K fCurrent i)
    (i : Fin m) (j : Fin n) : ℝ :=
  (DiscreteEM.posteriorPmf (Matrix.jointPmfFamily K hK) ⟨fCurrent, hfCurrent⟩ i
      (Matrix.observedPmf_jointPmfFamily_ne_zero_of_mulVec_pos K hK fCurrent hfCurrent i
        (hobsPos i)) j).toReal

/-- The real posterior weight at hidden state `j` and observation `i` is the point mass
of the posterior PMF for the joint family of `K`, converted to a real number. -/
theorem emPosteriorWeight_eq_posteriorPmf
    {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ) (hK : K.IsColStochasticRect)
    (fCurrent : Fin n → ℝ) (hfCurrent : fCurrent ∈ stdSimplex ℝ (Fin n))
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
    (fCurrent : Fin n → ℝ) (hfCurrent : fCurrent ∈ stdSimplex ℝ (Fin n))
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
    (g : Fin m → ℝ) (f : Fin n → ℝ) (hf : f ∈ stdSimplex ℝ (Fin n))
    (fCurrent : Fin n → ℝ) (hfCurrent : fCurrent ∈ stdSimplex ℝ (Fin n))
    (hobsPos : ∀ i, 0 < Matrix.mulVec K fCurrent i) : ℝ :=
  (r : ℝ) * ∑ i, g i *
    DiscreteEM.qFunction (Matrix.jointPmfFamily K hK) ⟨f, hf⟩ ⟨fCurrent, hfCurrent⟩ i
      (Matrix.observedPmf_jointPmfFamily_ne_zero_of_mulVec_pos K hK fCurrent hfCurrent i
        (hobsPos i))

/-- The matrix Q-function equals the sum of the single-observation discrete EM
functionals for `Matrix.jointPmfFamily K hK`, weighted by `g` and scaled by `r`. -/
theorem emQFunction_eq_sum
    {m n : ℕ} (r : ℕ) (K : Matrix (Fin m) (Fin n) ℝ) (hK : K.IsColStochasticRect)
    (g : Fin m → ℝ) (f : Fin n → ℝ) (hf : f ∈ stdSimplex ℝ (Fin n))
    (fCurrent : Fin n → ℝ) (hfCurrent : fCurrent ∈ stdSimplex ℝ (Fin n))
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
    (g : Fin m → ℝ) (f : Fin n → ℝ) (hf : f ∈ stdSimplex ℝ (Fin n))
    (fCurrent : Fin n → ℝ) (hfCurrent : fCurrent ∈ stdSimplex ℝ (Fin n))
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

end Matrix

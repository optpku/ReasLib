/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Probability.StochasticEM

/-!
# The E-step and M-step for a column-stochastic matrix

At the current simplex iterate, the conditional probability `P{X = j | Y = i}`
is the real posterior point mass. It is the quotient of the joint coordinate
mass by the observed row sum. The E-step objective scales the weighted sum of
single-observation `DiscreteEM.qFunction` values, using the matrix joint family
and the posterior at the current iterate. Equation (4.65) writes this objective
as a posterior-weighted double sum of split logarithms. The observation weights
are nonnegative, and both log arguments are positive whenever the observation
weight and posterior mass are positive.

Equation (4.66) gives the coordinate formula for the multiplicative M-step.
The update is defined for arbitrary real matrices and vectors using total
division. Positivity hypotheses belong to the theorems that require them.
-/

open scoped BigOperators

#check (_root_.Matrix.emPosteriorWeight :
  ∀ {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ) (hK : K.IsColStochasticRect)
    (fCurrent : Fin n → ℝ) (hfCurrent : fCurrent ∈ stdSimplex ℝ (Fin n))
    (hobsPos : ∀ i, 0 < Matrix.mulVec K fCurrent i)
    (i : Fin m) (j : Fin n), ℝ)

#check (_root_.Matrix.emPosteriorWeight_eq_posteriorPmf :
  ∀ {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ) (hK : K.IsColStochasticRect)
    (fCurrent : Fin n → ℝ) (hfCurrent : fCurrent ∈ stdSimplex ℝ (Fin n))
    (hobsPos : ∀ i, 0 < Matrix.mulVec K fCurrent i) (i : Fin m) (j : Fin n),
    Matrix.emPosteriorWeight K hK fCurrent hfCurrent hobsPos i j =
      (DiscreteEM.posteriorPmf (Matrix.jointPmfFamily K hK) ⟨fCurrent, hfCurrent⟩ i
        (Matrix.observedPmf_jointPmfFamily_ne_zero_of_mulVec_pos K hK fCurrent hfCurrent i
          (hobsPos i)) j).toReal)

#check (_root_.Matrix.emPosteriorWeight_eq_div :
  ∀ {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ) (hK : K.IsColStochasticRect)
    (fCurrent : Fin n → ℝ) (hfCurrent : fCurrent ∈ stdSimplex ℝ (Fin n))
    (hobsPos : ∀ i, 0 < Matrix.mulVec K fCurrent i)
    (i : Fin m) (j : Fin n),
    Matrix.emPosteriorWeight K hK fCurrent hfCurrent hobsPos i j =
      K i j * fCurrent j / ∑ l, K i l * fCurrent l)

#check (_root_.Matrix.emUpdate :
  ∀ {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ) (g : Fin m → ℝ) (fCurrent : Fin n → ℝ),
    Fin n → ℝ)

#check (_root_.Matrix.emUpdate_apply :
  ∀ {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ) (g : Fin m → ℝ) (fCurrent : Fin n → ℝ)
    (j : Fin n),
    Matrix.emUpdate K g fCurrent j =
      fCurrent j * ∑ i, K i j * (g i / ∑ l, K i l * fCurrent l))

#check (_root_.Matrix.emQFunction :
  ∀ {m n : ℕ} (r : ℕ) (K : Matrix (Fin m) (Fin n) ℝ) (hK : K.IsColStochasticRect)
    (g : Fin m → ℝ) (f : Fin n → ℝ) (hf : f ∈ stdSimplex ℝ (Fin n))
    (fCurrent : Fin n → ℝ) (hfCurrent : fCurrent ∈ stdSimplex ℝ (Fin n))
    (hobsPos : ∀ i, 0 < Matrix.mulVec K fCurrent i), ℝ)

#check (_root_.Matrix.emQFunction_eq_sum :
  ∀ {m n : ℕ} (r : ℕ) (K : Matrix (Fin m) (Fin n) ℝ) (hK : K.IsColStochasticRect)
    (g : Fin m → ℝ) (f : Fin n → ℝ) (hf : f ∈ stdSimplex ℝ (Fin n))
    (fCurrent : Fin n → ℝ) (hfCurrent : fCurrent ∈ stdSimplex ℝ (Fin n))
    (hobsPos : ∀ i, 0 < Matrix.mulVec K fCurrent i),
    Matrix.emQFunction r K hK g f hf fCurrent hfCurrent hobsPos =
      (r : ℝ) * ∑ i, g i *
        DiscreteEM.qFunction (Matrix.jointPmfFamily K hK) ⟨f, hf⟩ ⟨fCurrent, hfCurrent⟩ i
          (Matrix.observedPmf_jointPmfFamily_ne_zero_of_mulVec_pos K hK fCurrent hfCurrent i
            (hobsPos i)))

/- vogel | Chap04.Example_4_5_1 | ComputationalMethodsInverseProblems_Vogel_2002.Chap04.Example_4_5_1.EMStep
The weighted-posterior formula from equation (4.65).
-/
#check (_root_.Matrix.emQFunction_eq_weightedPosteriorSum :
  ∀ {m n : ℕ} (r : ℕ) (K : Matrix (Fin m) (Fin n) ℝ) (hK : K.IsColStochasticRect)
    (g : Fin m → ℝ) (f : Fin n → ℝ) (hf : f ∈ stdSimplex ℝ (Fin n))
    (fCurrent : Fin n → ℝ) (hfCurrent : fCurrent ∈ stdSimplex ℝ (Fin n))
    (hobsPos : ∀ i, 0 < Matrix.mulVec K fCurrent i)
    (hgNonneg : ∀ i, 0 ≤ g i)
    (hlog : ∀ i j, 0 < g i → 0 < Matrix.emPosteriorWeight K hK fCurrent hfCurrent hobsPos i j →
      0 < K i j ∧ 0 < f j),
    Matrix.emQFunction r K hK g f hf fCurrent hfCurrent hobsPos =
      ∑ i, ∑ j,
        (r : ℝ) * g i * (Real.log (K i j) + Real.log (f j)) *
          Matrix.emPosteriorWeight K hK fCurrent hfCurrent hobsPos i j)

public section

namespace NonnegativeEM

/-- The conditional weight `P{X = j | Y = i}` attached to the current iterate `fCurrent`,
specialized from the canonical `DiscreteEM.posteriorPmf`. -/
noncomputable abbrev posteriorWeight
    {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ) (hK : K.IsColStochasticRect)
    (fCurrent : Fin n → ℝ) (hfCurrent : fCurrent ∈ stdSimplex ℝ (Fin n))
    (hobsPos : ∀ i, 0 < Matrix.mulVec K fCurrent i)
    (i : Fin m) (j : Fin n) : ℝ :=
  Matrix.emPosteriorWeight K hK fCurrent hfCurrent hobsPos i j

/-- The conditional weight is the quotient `K i j * fCurrent j / ∑ l, K i l * fCurrent l`. -/
theorem posteriorWeight_eq
    {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ) (hK : K.IsColStochasticRect)
    (fCurrent : Fin n → ℝ) (hfCurrent : fCurrent ∈ stdSimplex ℝ (Fin n))
    (hobsPos : ∀ i, 0 < Matrix.mulVec K fCurrent i)
    (i : Fin m) (j : Fin n) :
    posteriorWeight K hK fCurrent hfCurrent hobsPos i j =
      K i j * fCurrent j / ∑ l, K i l * fCurrent l :=
  Matrix.emPosteriorWeight_eq_div K hK fCurrent hfCurrent hobsPos i j

/-- The multiplicative EM update from equation (4.66), defined for arbitrary real inputs. -/
noncomputable abbrev emUpdate
    {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ) (g : Fin m → ℝ) (fCurrent : Fin n → ℝ) :
    Fin n → ℝ :=
  Matrix.emUpdate K g fCurrent

/-- The M-step update is the displayed coordinate formula from equation `(4.66)`. -/
theorem emUpdate_apply
    {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ) (g : Fin m → ℝ) (fCurrent : Fin n → ℝ)
    (j : Fin n) :
    emUpdate K g fCurrent j =
      fCurrent j * ∑ i, K i j * (g i / ∑ l, K i l * fCurrent l) :=
  Matrix.emUpdate_apply K g fCurrent j

/-- The model-specific E-step objective, expressed as a weighted sum of the canonical
`DiscreteEM.qFunction` values for the joint family `Matrix.jointPmfFamily K hK`. -/
noncomputable abbrev qFunction
    {m n : ℕ} (r : ℕ) (K : Matrix (Fin m) (Fin n) ℝ) (hK : K.IsColStochasticRect)
    (g : Fin m → ℝ) (f : Fin n → ℝ) (hf : f ∈ stdSimplex ℝ (Fin n))
    (fCurrent : Fin n → ℝ) (hfCurrent : fCurrent ∈ stdSimplex ℝ (Fin n))
    (hobsPos : ∀ i, 0 < Matrix.mulVec K fCurrent i) : ℝ :=
  Matrix.emQFunction r K hK g f hf fCurrent hfCurrent hobsPos

/-- Under the source positivity hypotheses and the nonnegativity of `g`, the specialized
`qFunction` recovers the displayed weighted-posterior formula from equation `(4.65)`. -/
theorem qFunction_eq_weightedPosteriorSum
    {m n : ℕ} (r : ℕ) (K : Matrix (Fin m) (Fin n) ℝ) (hK : K.IsColStochasticRect)
    (g : Fin m → ℝ) (f : Fin n → ℝ) (hf : f ∈ stdSimplex ℝ (Fin n))
    (fCurrent : Fin n → ℝ) (hfCurrent : fCurrent ∈ stdSimplex ℝ (Fin n))
    (hobsPos : ∀ i, 0 < Matrix.mulVec K fCurrent i)
    (hgNonneg : ∀ i, 0 ≤ g i)
    (hlog : ∀ i j, 0 < g i → 0 < posteriorWeight K hK fCurrent hfCurrent hobsPos i j →
      0 < K i j ∧ 0 < f j) :
    qFunction r K hK g f hf fCurrent hfCurrent hobsPos =
      ∑ i, ∑ j,
        (r : ℝ) * g i * (Real.log (K i j) + Real.log (f j)) *
          posteriorWeight K hK fCurrent hfCurrent hobsPos i j :=
  Matrix.emQFunction_eq_weightedPosteriorSum r K hK g f hf fCurrent hfCurrent hobsPos hgNonneg hlog

end NonnegativeEM

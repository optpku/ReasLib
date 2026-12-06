/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Probability.StochasticEM
public import ReasLib.Analysis.Convex.MulLog

/-!
# Exercise 4.21: the nonnegative EM update

The EM update (4.66) maximizes the posterior-quotient objective (4.65) over admissible
candidates and preserves the simplex constraints (4.51) and (4.52). The displayed comparison
and simplex feasibility require positive model output on the positive support of the observed
vector `g`. The Q-function comparison uses positive model output at every observation.
-/

open scoped BigOperators

/- vogel | Chap04.Exercise_4_21 | ComputationalMethodsInverseProblems_Vogel_2002.Chap04.Exercise_4_21
For a column-stochastic kernel and simplex observation and current vectors, the comparison
candidate is nonnegative, has mass one, and is positive wherever both the observation weight
and its posterior quotient are positive. On that support, the kernel coefficient is positive.
The objective splits into a log-kernel term independent of the candidate and a weighted
log sum scaled by the sample count. The update coordinates supply the weights. A positive
update coordinate has a positive observation-weighted posterior contribution, so the
candidate positivity condition applies at that coordinate.
-/
#check (_root_.Matrix.emUpdate_maximizes_weightedPosteriorQuotientSum :
    ∀ {m n : ℕ} (r : ℕ) (K : Matrix (Fin m) (Fin n) ℝ) (g : Fin m → ℝ)
    (fCurrent : Fin n → ℝ) (f : Fin n → ℝ) (hK : K.IsColStochasticRect)
    (hg : g ∈ stdSimplex ℝ (Fin m)) (hfCurrent : fCurrent ∈ stdSimplex ℝ (Fin n))
    (hmodelSupport : ∀ i, 0 < g i → 0 < Matrix.mulVec K fCurrent i)
    (hEq : ∑ j, f j = 1)
    (hfNonneg : ∀ j, 0 ≤ f j)
    (hlogCandidate : ∀ i j, 0 < g i →
      0 < K i j * fCurrent j / Matrix.mulVec K fCurrent i → 0 < f j),
    ∑ i, ∑ j,
        (r : ℝ) * g i * (Real.log (K i j) + Real.log (f j)) *
          (K i j * fCurrent j / Matrix.mulVec K fCurrent i) ≤
      ∑ i, ∑ j,
        (r : ℝ) * g i * (Real.log (K i j) + Real.log (Matrix.emUpdate K g fCurrent j)) *
          (K i j * fCurrent j / Matrix.mulVec K fCurrent i))

/- The update is nonnegative (4.51) and has mass one (4.52) when the model output is
positive wherever the observed probability vector `g` is positive. -/
#check (_root_.Matrix.emUpdate_mem_stdSimplex :
    ∀ {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ) (g : Fin m → ℝ) (fCurrent : Fin n → ℝ)
    (hK : K.IsColStochasticRect) (hg : g ∈ stdSimplex ℝ (Fin m))
    (hfCurrent : fCurrent ∈ stdSimplex ℝ (Fin n))
    (hmodelSupport : ∀ i, 0 < g i → 0 < Matrix.mulVec K fCurrent i),
    Matrix.emUpdate K g fCurrent ∈ stdSimplex ℝ (Fin n))

/- Each update coordinate is the observation-weighted sum of the posterior quotients
at the current iterate, using total real division. -/
#check (_root_.Matrix.emUpdate_apply_eq_sum_posteriorQuotient :
    ∀ {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ) (g : Fin m → ℝ) (fCurrent : Fin n → ℝ)
    (j : Fin n),
    Matrix.emUpdate K g fCurrent j =
      ∑ i, g i * (K i j * fCurrent j / Matrix.mulVec K fCurrent i))

/- On `Fin n`, simplex membership for `u` and `v` supplies coordinatewise nonnegativity
and makes both masses equal to one. Thus the `u`-weighted log sum is maximized at `u`
among simplex candidates positive wherever `u` is positive. -/
#check (_root_.Real.sum_mul_log_le_sum_mul_log_self :
    ∀ {ι : Type*} [Fintype ι] (u v : ι → ℝ)
      (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
      (hsum : ∑ i, u i = ∑ i, v i) (hpos : ∀ i, 0 < u i → 0 < v i),
      ∑ i, u i * Real.log (v i) ≤ ∑ i, u i * Real.log (u i))

/- With positive model output at every observation, the update maximizes the M-step
Q-function on simplex candidates positive wherever the observation weight and the current
posterior quotient are both positive. -/
#check (_root_.Matrix.emUpdate_isMaxOn_emQFunction :
    ∀ {m n : ℕ} (r : ℕ) (K : Matrix (Fin m) (Fin n) ℝ) (g : Fin m → ℝ)
    (fCurrent : Fin n → ℝ) (hK : K.IsColStochasticRect) (hg : g ∈ stdSimplex ℝ (Fin m))
    (hfCurrent : fCurrent ∈ stdSimplex ℝ (Fin n))
    (hobsPos : ∀ i, 0 < Matrix.mulVec K fCurrent i),
    IsMaxOn
      (fun f : stdSimplex ℝ (Fin n) ↦
        Matrix.emQFunction r K hK g f f.2 fCurrent hfCurrent hobsPos)
      {f | ∀ i j, 0 < g i →
        0 < K i j * fCurrent j / Matrix.mulVec K fCurrent i → 0 < f j}
      ⟨Matrix.emUpdate K g fCurrent,
        Matrix.emUpdate_mem_stdSimplex K g fCurrent hK hg hfCurrent
          (fun i _ ↦ hobsPos i)⟩)

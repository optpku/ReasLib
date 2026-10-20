import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Filter.Extr
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_34

import ReasLib.Analysis.Convex.Softmax

open scoped BigOperators

noncomputable section

variable {n : ℕ}

#check (softmax_point : (Fin n → ℝ) → Fin n → ℝ)

#check (entropy_linear_objective : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)

/- Proposition 3.35: every coordinate of the softmax point is strictly positive. -/
#check (softmax_point_pos : ∀ (y : Fin n → ℝ) (i : Fin n), 0 < softmax_point y i)

#check (sum_softmax_point : ∀ [NeZero n] (y : Fin n → ℝ), ∑ i, softmax_point y i = 1)

#check (softmax_point_mem_stdSimplex :
  ∀ [NeZero n] (y : Fin n → ℝ), softmax_point y ∈ stdSimplex ℝ (Fin n))

#check (softmax_point_add_const : ∀ (y : Fin n → ℝ) (c : ℝ),
  softmax_point (fun i ↦ y i + c) = softmax_point y)

#check (neZero_of_mem_stdSimplex :
  ∀ {x : Fin n → ℝ}, x ∈ stdSimplex ℝ (Fin n) → NeZero n)

#check (softmax_point_log : ∀ (y : Fin n → ℝ) (i : Fin n),
  Real.log (softmax_point y i) = y i - Real.log (∑ j, Real.exp (y j)))

#check (entropyLinearObjective_softmax_eq_negLogSumExp : ∀ [NeZero n] (y : Fin n → ℝ),
  entropy_linear_objective y (softmax_point y) = -Real.log (∑ j, Real.exp (y j)))

#check (entropyLinearObjective_softmaxGap_eq_sumLogRatio : ∀ (y x : Fin n → ℝ),
  x ∈ stdSimplex ℝ (Fin n) →
  entropy_linear_objective y (softmax_point y) - entropy_linear_objective y x =
    ∑ i, x i * Real.log (softmax_point y i / x i))

#check (softmaxRatio_logProd_eq_sumLogRatio : ∀ (y x : Fin n → ℝ),
  x ∈ stdSimplex ℝ (Fin n) →
  Real.log (∏ i, (softmax_point y i / x i) ^ x i) =
    ∑ i, x i * Real.log (softmax_point y i / x i))

#check (softmaxRatio_arithMean_le_one : ∀ (y x : Fin n → ℝ),
  x ∈ stdSimplex ℝ (Fin n) → ∑ i, x i * (softmax_point y i / x i) ≤ 1)

#check (entropyLinearObjective_softmax_le : ∀ (y x : Fin n → ℝ),
  x ∈ stdSimplex ℝ (Fin n) →
  entropy_linear_objective y (softmax_point y) ≤ entropy_linear_objective y x)

#check (softmax_eq_of_objective_eq : ∀ (y x : Fin n → ℝ),
  x ∈ stdSimplex ℝ (Fin n) →
  entropy_linear_objective y x = entropy_linear_objective y (softmax_point y) →
  x = softmax_point y)

#check (isMinOn_stdSimplex_entropyLinearObjective_pos : ∀ (y xstar : Fin n → ℝ),
  xstar ∈ stdSimplex ℝ (Fin n) →
  IsMinOn (entropy_linear_objective y) (stdSimplex ℝ (Fin n)) xstar →
  ∀ i, 0 < xstar i)

/-- Proposition 3.35: if `xstar` is a strictly positive minimizer of
`entropy_linear_objective y`, equivalently
`x ↦ ∑ i, x i * log (x i) - ∑ i, y i * x i`, on the unit simplex
`Δ_n = stdSimplex ℝ (Fin n)`, then `xstar` is the softmax point `softmax_point y`. -/
theorem softmax_eq_of_min_pos
    (y xstar : Fin n → ℝ)
    (hxstar_mem : xstar ∈ stdSimplex ℝ (Fin n))
    (hxstar_pos : ∀ i, 0 < xstar i)
    (hmin : IsMinOn (entropy_linear_objective y) (stdSimplex ℝ (Fin n)) xstar) :
    xstar = softmax_point y := by
  exact softmax_eq_of_min y xstar hxstar_mem hmin

#check (softmax_eq_of_min : ∀ (y xstar : Fin n → ℝ),
  xstar ∈ stdSimplex ℝ (Fin n) →
  IsMinOn (entropy_linear_objective y) (stdSimplex ℝ (Fin n)) xstar →
  xstar = softmax_point y)

end

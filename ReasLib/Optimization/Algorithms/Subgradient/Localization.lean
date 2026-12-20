/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Subdifferential.Localization
public import ReasLib.Optimization.BestValue
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-!
# Objective bounds from subgradient localization

For a function that is Lipschitz on a ball about a global minimizer, a bound on
the smallest signed subgradient localization among the samples gives a bound
on the best sampled objective gap after multiplication by the Lipschitz
constant. The module specializes this estimate to a localization bound given
by a ratio of sums of step sizes and their squares.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization* (2004), Chapter 3.
-/

public section

open scoped BigOperators

universe u

namespace ReasLib.Optimization.Subgradient

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Suppose that `xStar` is a global minimizer of `f`, that `f` is `M`-Lipschitz on the
closed ball of radius `R` about `xStar`, and that the initial sample lies in that ball.
If the minimum signed localization of the first `k + 1` samples using their chosen
subgradients is at most `b`, then the best sampled objective gap is at most `M * b`. -/
theorem best_value_gap_le_lipschitz_mul_of_localization_le
    {f : V → ℝ} {g : V → V}
    (xSeq : ℕ → V) {xStar : V} (hxStar : IsMinOn f Set.univ xStar)
    (k : ℕ) {R b : ℝ} {M : NNReal}
    (hg : ∀ i : Fin (k + 1), IsSubgradientAt (fun y ↦ (f y : WithTop ℝ)) (xSeq i) (g (xSeq i)))
    (hLip : LipschitzOnWith M f (Metric.closedBall xStar R))
    (hR : ‖xSeq 0 - xStar‖ ≤ R)
    (hvb : (⨅ i : Fin (k + 1), subgradientLocalizationMeasure g xStar (xSeq i)) ≤ b) :
    (⨅ i : Fin (k + 1), f (xSeq i)) - f xStar ≤ (M : ℝ) * b := by
  let v : ℕ → ℝ := fun i ↦ subgradientLocalizationMeasure g xStar (xSeq i)
  let rStar : ℝ := ⨅ i : Fin (k + 1), v i
  have hbest :
      (((⨅ i : Fin (k + 1), f (xSeq i)) - f xStar : ℝ) : WithTop ℝ) ≤
        pointwiseGrowthFunction f xStar rStar :=
    bestFunctionValueGapUpTo_le_modulusAtBestRadius f (pointwiseGrowthFunction f xStar)
      (pointwiseGrowthFunction_monotone f xStar) xSeq xStar v k
      (fun i ↦ sub_le_pointwiseGrowthFunction_of_localizationMeasure xStar (xSeq i) (hg i))
  have hv_nonneg (i : Fin (k + 1)) : 0 ≤ v i :=
    subgradientLocalizationMeasure_nonneg_of_isSubgradientAt (hg i)
      (isMinOn_univ_iff.mp hxStar (xSeq i))
  have hrStar_nonneg : 0 ≤ rStar := le_ciInf hv_nonneg
  have hrStar_le_v0 : rStar ≤ v 0 :=
    ciInf_le ⟨0, fun _ ⟨i, hi⟩ ↦ hi ▸ hv_nonneg i⟩ (0 : Fin (k + 1))
  have hv0_le : v 0 ≤ ‖xSeq 0 - xStar‖ := by
    change subgradientLocalizationMeasure g xStar (xSeq 0) ≤ ‖xSeq 0 - xStar‖
    by_cases hzero : g (xSeq 0) = 0
    · rw [subgradientLocalizationMeasure_eq_zero_of_eq_zero (g := g) hzero]
      exact norm_nonneg _
    · rw [subgradientLocalizationMeasure_eq_inner_div_norm_of_ne_zero (g := g) hzero]
      have hinner_le :
          inner ℝ (g (xSeq 0)) (xSeq 0 - xStar) ≤
            ‖g (xSeq 0)‖ * ‖xSeq 0 - xStar‖ :=
        (le_abs_self _).trans (abs_real_inner_le_norm _ _)
      have hnorm_pos : 0 < ‖g (xSeq 0)‖ := norm_pos_iff.mpr hzero
      exact (div_le_iff₀ hnorm_pos).2 (by simpa [mul_comm] using hinner_le)
  have hrStar_le_R : rStar ≤ R := hrStar_le_v0.trans (hv0_le.trans hR)
  have hω_le :
      pointwiseGrowthFunction f xStar rStar ≤ (((M : ℝ) * rStar : ℝ) : WithTop ℝ) :=
    pointwiseGrowthFunction_le_lipschitz_mul hLip hrStar_nonneg hrStar_le_R
  exact (WithTop.coe_le_coe.mp (hbest.trans hω_le)).trans
    (mul_le_mul_of_nonneg_left hvb M.2)

/-- For a global minimizer `xStar` of a function with subgradient selection `g`, suppose
`f` is `M`-Lipschitz on the closed ball of radius `R` about `xStar` and the initial sample
lies in that ball. If the minimum signed localization through step `k` is bounded by
`(R^2 + ∑ hᵢ^2) / (2 * ∑ hᵢ)`, with sums from zero through `k`, then the best sampled
objective gap is at most `M` times that ratio. -/
theorem best_value_gap_le_lipschitz_mul_stepsize_ratio
    {f : V → ℝ} {g : V → V}
    (hg : ∀ x : V, IsSubgradientAt (fun y ↦ (f y : WithTop ℝ)) x (g x))
    (xSeq : ℕ → V) {xStar : V} (hxStar : IsMinOn f Set.univ xStar)
    (h : ℕ → ℝ) (k : ℕ) {R : ℝ} {M : NNReal}
    (hLip : LipschitzOnWith M f (Metric.closedBall xStar R))
    (hR : ‖xSeq 0 - xStar‖ ≤ R)
    (hvk :
      (⨅ i : Fin (k + 1), subgradientLocalizationMeasure g xStar (xSeq i)) ≤
        (R ^ (2 : ℕ) + ∑ i : Fin (k + 1), (h i) ^ (2 : ℕ)) /
          (2 * ∑ i : Fin (k + 1), h i)) :
    (⨅ i : Fin (k + 1), f (xSeq i)) - f xStar ≤
      (M : ℝ) *
        ((R ^ (2 : ℕ) + ∑ i : Fin (k + 1), (h i) ^ (2 : ℕ)) /
          (2 * ∑ i : Fin (k + 1), h i)) :=
  best_value_gap_le_lipschitz_mul_of_localization_le xSeq hxStar k
    (fun i ↦ hg (xSeq i)) hLip hR hvk

end ReasLib.Optimization.Subgradient

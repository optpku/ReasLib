/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.Tikhonov.BiasLimit

/-!
# Exercise 7.17: the saturated bias limit in equation (7.77)

When `2 * p - q < -1`, the second term `T₂` in equation (7.74) satisfies
`T₂ = α² * (‖f_true‖²_{K* K} + o(1))`. The finite sum is indexed by
`k = 0, ..., N - 1`, with book index `i = k + 1`.

Dominated convergence gives the limit of the normalized finite sum as
`α → 0` through eventually nonnegative parameters and `N → ∞`. The singular-value
and Fourier-coefficient decay assumptions identify its limiting power series
with `adjointCompSourceNormSq`; the saturation inequality proves that this
source series is summable. The final theorem gives an explicit vanishing
remainder, expressing precisely the second equality in equation (7.77).

This bias limit does not require the extra coupling condition between `N`
and `α` used for the variance asymptotics elsewhere on the source page.
-/

open Filter
open scoped Topology BigOperators

namespace TikhonovEstimation

/- vogel | Chap07.Exercise_7_17 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Exercise_7_17
The second equality in equation (7.77) holds at every index, including where
`α = 0`. The function `r` tending to zero represents the `o(1)` term.
-/
#check (_root_.TikhonovEstimation.saturatedBias_eq_sourceNormSq_add_vanishing :
  ∀ {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {K : H →L[ℝ] F}
    (S : ContinuousLinearMap.SingularSystem K) (h_length : S.length = ⊤) (fTrue : H)
    {b c p q : ℝ} (_hc : 0 < c)
    (_h_singular : S.HasAlgebraicSingularValueSquareDecay h_length c p)
    (_h_fourier : S.HasAlgebraicFourierCoefficientSquareDecay h_length fTrue b q)
    (_hs : 2 * p - q < -1) {ι : Type*} {l : Filter ι}
    {α : ι → ℝ} {N : ι → ℕ} (_hα : Tendsto α l (nhds 0))
    (_hα_nonneg : ∀ᶠ x in l, 0 ≤ α x) (_hN : Tendsto N l atTop),
    ∃ r : ι → ℝ, Tendsto r l (nhds 0) ∧ ∀ x,
      (α x) ^ 2 * (b / c ^ 2) * ∑ k ∈ Finset.range (N x),
        ((k : ℝ) + 1) ^ (2 * p - q) /
          (1 + (α x / c) * ((k : ℝ) + 1) ^ p) ^ 2 =
      (α x) ^ 2 * (adjointCompSourceNormSq S h_length fTrue + r x))

#check (_root_.TikhonovEstimation.adjointCompSourceSeries_eq_of_algebraicDecay :
  ∀ {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {K : H →L[ℝ] F}
    (S : ContinuousLinearMap.SingularSystem K) (h_length : S.length = ⊤) (fTrue : H)
    {b c p q : ℝ}
    (_h_singular : S.HasAlgebraicSingularValueSquareDecay h_length c p)
    (_h_fourier : S.HasAlgebraicFourierCoefficientSquareDecay h_length fTrue b q) (i : ℕ+),
    adjointCompSourceSeries S h_length fTrue i = (b / c ^ 2) * (i : ℝ) ^ (2 * p - q))

#check (_root_.TikhonovEstimation.adjointCompSourceNormSq_eq_of_algebraicDecay :
  ∀ {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {K : H →L[ℝ] F}
    (S : ContinuousLinearMap.SingularSystem K) (h_length : S.length = ⊤) (fTrue : H)
    {b c p q : ℝ}
    (_h_singular : S.HasAlgebraicSingularValueSquareDecay h_length c p)
    (_h_fourier : S.HasAlgebraicFourierCoefficientSquareDecay h_length fTrue b q),
    adjointCompSourceNormSq S h_length fTrue =
      (b / c ^ 2) * ∑' k : ℕ, ((k : ℝ) + 1) ^ (2 * p - q))

#check (_root_.TikhonovEstimation.adjointCompSourceSeries_summable_of_saturation :
  ∀ {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {K : H →L[ℝ] F}
    (S : ContinuousLinearMap.SingularSystem K) (h_length : S.length = ⊤) (fTrue : H)
    {b c p q : ℝ}
    (_h_singular : S.HasAlgebraicSingularValueSquareDecay h_length c p)
    (_h_fourier : S.HasAlgebraicFourierCoefficientSquareDecay h_length fTrue b q)
    (_hs : 2 * p - q < -1),
    Summable (adjointCompSourceSeries S h_length fTrue))

#check (_root_.TikhonovEstimation.normalizedBias_tendsto_of_saturation :
  ∀ {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {K : H →L[ℝ] F}
    (S : ContinuousLinearMap.SingularSystem K) (h_length : S.length = ⊤) (fTrue : H)
    {b c p q : ℝ} (_hc : 0 < c)
    (_h_singular : S.HasAlgebraicSingularValueSquareDecay h_length c p)
    (_h_fourier : S.HasAlgebraicFourierCoefficientSquareDecay h_length fTrue b q)
    (_hs : 2 * p - q < -1) {ι : Type*} {l : Filter ι}
    {α : ι → ℝ} {N : ι → ℕ} (_hα : Tendsto α l (nhds 0))
    (_hα_nonneg : ∀ᶠ x in l, 0 ≤ α x) (_hN : Tendsto N l atTop),
    Tendsto (fun x ↦ (b / c ^ 2) * ∑ k ∈ Finset.range (N x),
      ((k : ℝ) + 1) ^ (2 * p - q) /
        (1 + (α x / c) * ((k : ℝ) + 1) ^ p) ^ 2)
      l (nhds (adjointCompSourceNormSq S h_length fTrue)))

end TikhonovEstimation

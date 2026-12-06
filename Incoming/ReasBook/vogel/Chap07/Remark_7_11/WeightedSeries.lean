/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.WeightedSourceSeries
public import ReasLib.Analysis.InverseProblems.FilterSeries.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Weighted source-condition series

The summability criterion compares the exact square-decay exponents for the
singular values and generalized Fourier coefficients of an infinite singular system.
-/

namespace ContinuousLinearMap.SingularSystem

universe u v

/- vogel | Chap07.Remark_7_11 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Remark_7_11.WeightedSeries
The weighted source-condition series from (7.54) divides squared generalized
Fourier coefficients by squared singular values. Under the exact algebraic
square-decay laws (7.49) and (7.53), with a nonzero Fourier prefactor, the series
is summable exactly when `q > p + 1`. This retains the source-prose continuation
toward (7.55), whose displayed formula remains unspecified here.
-/
#check (@_root_.ContinuousLinearMap.SingularSystem.weightedSourceSeriesSummable_iff_decayThreshold :
  ∀ {H₁ : Type u} {H₂ : Type v}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {K : H₁ →L[ℝ] H₂}
    (S : SingularSystem K) (h_length : S.length = ⊤) (fTrue : H₁)
    {b c p q : ℝ}
    (_ : S.HasAlgebraicSingularValueSquareDecay h_length c p)
    (_ : S.HasAlgebraicFourierCoefficientSquareDecay h_length fTrue b q)
    (_ : b ≠ 0),
    Summable (S.weightedSourceSeries h_length fTrue) ↔ q > p + 1)

#check (@_root_.ContinuousLinearMap.SingularSystem.weightedSourceSeries :
  ∀ {H₁ : Type u} {H₂ : Type v}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {K : H₁ →L[ℝ] H₂}
    (S : SingularSystem K), S.length = ⊤ → H₁ → ℕ+ → ℝ)

#check (@_root_.ContinuousLinearMap.SingularSystem.weightedSourceSeries_apply :
  ∀ {H₁ : Type u} {H₂ : Type v}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {K : H₁ →L[ℝ] H₂}
    (S : SingularSystem K) (h_length : S.length = ⊤) (fTrue : H₁) (i : ℕ+),
    S.weightedSourceSeries h_length fTrue i =
      S.generalizedFourierCoefficientSequence h_length fTrue i ^ 2 /
        (S.singularValueSequence h_length i ^ 2))

end ContinuousLinearMap.SingularSystem

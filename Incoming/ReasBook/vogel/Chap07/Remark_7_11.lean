/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.AdjointRange

/-!
Remark 7.11 (alternate source-condition discussion).

The ReasLib module `AdjointRange` gives the Section 1.2.2 range-membership
criterion. The ReasLib module `WeightedSourceSeries` defines the weighted source
series (7.54) and gives its decay threshold. Under the exact algebraic decay
laws (7.49) and (7.53), the series is summable exactly when `q > p + 1` if the
Fourier prefactor is nonzero.
-/

namespace ContinuousLinearMap.SingularSystem

universe u v

/- vogel | Chap07.Remark_7_11 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Remark_7_11
For a vector orthogonal to the kernel, membership in the adjoint range is
equivalent to summability of the weighted singular-system series (7.54).
-/
#check (@_root_.ContinuousLinearMap.SingularSystem.adjoint_mem_range_iff_weightedSourceSeriesSummable :
  ∀ {H₁ : Type u} {H₂ : Type v}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {K : H₁ →L[ℝ] H₂}
    (S : SingularSystem K) (h_length : S.length = ⊤) (fTrue : H₁)
    (_ : fTrue ∈ K.kerᗮ),
    fTrue ∈ K.adjoint.range ↔ Summable (S.weightedSourceSeries h_length fTrue))

/-
Remark 7.11 display note. The recovered displayed equation `(7.55)` is still
textually inconsistent, so this file does not fix one coordinate-level Lean
formula for that display. Instead it exposes the source-prose threshold bridge
through `weightedSourceSeriesSummable_iff_decayThreshold` on the concrete owner
`ContinuousLinearMap.SingularSystem.weightedSourceSeries`.
-/

#check (@_root_.ContinuousLinearMap.SingularSystem.weightedSourceSeries :
  ∀ {H₁ : Type u} {H₂ : Type v}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {K : H₁ →L[ℝ] H₂}
    (S : SingularSystem K), S.length = ⊤ → H₁ → ℕ+ → ℝ)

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

end ContinuousLinearMap.SingularSystem

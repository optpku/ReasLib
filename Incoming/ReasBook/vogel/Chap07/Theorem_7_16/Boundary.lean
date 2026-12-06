/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.TSVD.EstimationBoundary

/-!
# Boundary comparisons for Theorem 7.16

The backward step in equation (7.59) gives strict comparisons at the
endpoints and forces eventual interiority of the minimizing cutoff.
-/

open TsvdEstimation

universe u v w

/- Helper for Theorem 7.16: the backward-step expression `(7.59)` of the TSVD
expected squared estimation-error objective is monotone in the truncation
index, because `m ↦ m ^ (-q)` is antitone and `m ↦ m ^ p` is monotone. -/
#check (_root_.TsvdEstimation.stepExpr_mono :
  ∀ (b c p q σ : ℝ), 0 < b → 0 < c → 1 < p → 1 < q →
    ∀ {n j₁ j₂ : ℕ}, 0 < j₁ → j₁ ≤ j₂ →
    -b * (j₁ : ℝ) ^ (-q) + ((σ ^ 2) / (n : ℝ)) * (1 / c) * (j₁ : ℝ) ^ p ≤
      -b * (j₂ : ℝ) ^ (-q) + ((σ ^ 2) / (n : ℝ)) * (1 / c) * (j₂ : ℝ) ^ p)

/- Helper for Theorem 7.16: at the diagonal index `m = n` the backward step
`(7.59)` is eventually positive, because the noise term grows like
`n ^ (p - 1)` while the decaying signal term stays bounded. -/
#check (_root_.TsvdEstimation.stepExpr_diagonal_pos_eventually :
  ∀ (b c p q σ : ℝ), 0 < b → 0 < c → 1 < p → 1 < q → 0 < σ →
    ∀ᶠ n : ℕ in Filter.atTop,
      0 < -b * (n : ℝ) ^ (-q) + ((σ ^ 2) / (n : ℝ)) * (1 / c) * (n : ℝ) ^ p)

/- Helper for Theorem 7.16: if the backward step at `n` is positive, the TSVD
expected squared estimation-error objective is nondecreasing on the indices
`m ≥ n`, by telescoping the monotone steps. -/
#check (_root_.TsvdEstimation.expectedSqErrorObjective_mono_of_step_pos :
  ∀ {Ω : Type u} [MeasurableSpace Ω]
    {H : Type v} {F : Type w}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (K : ℕ → H →L[ℝ] F) (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
    (h_length : ∀ n, (S n).length = ⊤) (fTrue : H) (b c p q σ : ℝ)
    (η : ℕ → Ω → F) (Rtsvd : ℕ → ℕ → F →L[ℝ] H),
    0 < b → 0 < c → 1 < p → 1 < q → 0 < σ →
    (∀ n, MeasureTheory.MemLp (η n) 2 μ) →
    (∀ n, ∫ ω, η n ω ∂μ = 0) →
    (∀ n i,
      ∫ ω,
        (inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) i) : F) (η n ω)) ^ 2 ∂μ =
          σ ^ 2 / (n : ℝ)) →
    (∀ n, (S n).HasAlgebraicSingularValueSquareDecay (h_length n) c p) →
    (∀ n, (S n).HasAlgebraicFourierCoefficientSquareDecay (h_length n) fTrue b q) →
    IsTsvdReconstructionFamily K S h_length Rtsvd →
    ∀ {n : ℕ}, 0 < n →
    (0 < -b * (n : ℝ) ^ (-q) + ((σ ^ 2) / (n : ℝ)) * (1 / c) * (n : ℝ) ^ p) →
    ∀ {m : ℕ}, n ≤ m →
    expectedSqErrorObjective μ K Rtsvd fTrue η n n ≤
      expectedSqErrorObjective μ K Rtsvd fTrue η n m)

/- Helper for Theorem 7.16: eventually the objective at truncation index `1` is
strictly smaller than at the boundary index `0`, since the backward step at `1`
equals `-b + σ ^ 2 / (n * c)`. -/
#check (_root_.TsvdEstimation.expectedSqErrorObjective_one_lt_zero_eventually :
  ∀ {Ω : Type u} [MeasurableSpace Ω]
    {H : Type v} {F : Type w}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (K : ℕ → H →L[ℝ] F) (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
    (h_length : ∀ n, (S n).length = ⊤) (fTrue : H) (b c p q σ : ℝ)
    (η : ℕ → Ω → F) (Rtsvd : ℕ → ℕ → F →L[ℝ] H),
    0 < b → 0 < c → 1 < p → 1 < q → 0 < σ →
    (∀ n, MeasureTheory.MemLp (η n) 2 μ) →
    (∀ n, ∫ ω, η n ω ∂μ = 0) →
    (∀ n i,
      ∫ ω,
        (inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) i) : F) (η n ω)) ^ 2 ∂μ =
          σ ^ 2 / (n : ℝ)) →
    (∀ n, (S n).HasAlgebraicSingularValueSquareDecay (h_length n) c p) →
    (∀ n, (S n).HasAlgebraicFourierCoefficientSquareDecay (h_length n) fTrue b q) →
    IsTsvdReconstructionFamily K S h_length Rtsvd →
    ∀ᶠ n : ℕ in Filter.atTop,
      expectedSqErrorObjective μ K Rtsvd fTrue η n 1 <
        expectedSqErrorObjective μ K Rtsvd fTrue η n 0)

/- Helper for Theorem 7.16: eventually the objective at the upper boundary
index `n` is strictly larger than at `n - 1`. -/
#check (_root_.TsvdEstimation.expectedSqErrorObjective_pred_lt_self_eventually :
  ∀ {Ω : Type u} [MeasurableSpace Ω]
    {H : Type v} {F : Type w}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (K : ℕ → H →L[ℝ] F) (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
    (h_length : ∀ n, (S n).length = ⊤) (fTrue : H) (b c p q σ : ℝ)
    (η : ℕ → Ω → F) (Rtsvd : ℕ → ℕ → F →L[ℝ] H),
    0 < b → 0 < c → 1 < p → 1 < q → 0 < σ →
    (∀ n, MeasureTheory.MemLp (η n) 2 μ) →
    (∀ n, ∫ ω, η n ω ∂μ = 0) →
    (∀ n i,
      ∫ ω,
        (inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) i) : F) (η n ω)) ^ 2 ∂μ =
          σ ^ 2 / (n : ℝ)) →
    (∀ n, (S n).HasAlgebraicSingularValueSquareDecay (h_length n) c p) →
    (∀ n, (S n).HasAlgebraicFourierCoefficientSquareDecay (h_length n) fTrue b q) →
    IsTsvdReconstructionFamily K S h_length Rtsvd →
    ∀ᶠ n : ℕ in Filter.atTop,
      expectedSqErrorObjective μ K Rtsvd fTrue η n (n - 1) <
        expectedSqErrorObjective μ K Rtsvd fTrue η n n)

/- vogel | Chap07.Theorem_7_16 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Theorem_7_16.Boundary
Helper for Theorems 7.16 and 7.18: any family minimizing the TSVD expected
squared estimation-error objective on `𝒵(n)` eventually avoids the boundary
values `0` and `n`, because the neighbouring indices `1` and `n - 1` are
eventually strictly better. -/
#check (_root_.TsvdEstimation.expectedSqErrorObjective_minimizer_interior_eventually :
  ∀ {Ω : Type u} [MeasurableSpace Ω]
    {H : Type v} {F : Type w}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (K : ℕ → H →L[ℝ] F) (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
    (h_length : ∀ n, (S n).length = ⊤) (fTrue : H) (b c p q σ : ℝ)
    (η : ℕ → Ω → F) (Rtsvd : ℕ → ℕ → F →L[ℝ] H),
    0 < b → 0 < c → 1 < p → 1 < q → 0 < σ →
    (∀ n, MeasureTheory.MemLp (η n) 2 μ) →
    (∀ n, ∫ ω, η n ω ∂μ = 0) →
    (∀ n i,
      ∫ ω,
        (inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) i) : F) (η n ω)) ^ 2 ∂μ =
          σ ^ 2 / (n : ℝ)) →
    (∀ n, (S n).HasAlgebraicSingularValueSquareDecay (h_length n) c p) →
    (∀ n, (S n).HasAlgebraicFourierCoefficientSquareDecay (h_length n) fTrue b q) →
    IsTsvdReconstructionFamily K S h_length Rtsvd →
    ∀ {mE : ℕ → ℕ},
    (∀ n, IsMinOn (expectedSqErrorObjective μ K Rtsvd fTrue η n) (admissibleIndexSet n) (mE n)) →
    ∀ᶠ n in Filter.atTop, 0 < mE n ∧ mE n < n)

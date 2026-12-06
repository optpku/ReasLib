/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Order.Filter.Extr
public import ReasLib.Analysis.InverseProblems.FilterSeries.Basic
public import ReasLib.Analysis.InverseProblems.NoiseAmplification
public import ReasLib.Analysis.InverseProblems.TSVD.OptimalIndex

/-!
# Interior minimizers of the TSVD estimation risk

The signed risk differences at an interior minimizer give real balance-point
bounds and the corresponding natural truncation-index window.
-/

public section

noncomputable section

namespace TsvdEstimation

universe u v w

/- vogel | Chap07.Prop_7_15 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Prop_7_15

Proposition 7.15 (1). For an interior minimizer `mStar` of the concrete TSVD
expected squared estimation-error objective on the source admissible set
`𝒵(n) = admissibleIndexSet n`, the backward discrete difference has the
explicit Chapter 7 formula `(7.59)` and is nonpositive. -/
#check (_root_.TsvdEstimation.backwardDiffNonpos :
  ∀ {Ω : Type u} [MeasurableSpace Ω] {H : Type v} {F : Type w}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (K : ℕ → H →L[ℝ] F) (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
    (h_length : ∀ n, (S n).length = ⊤)
    (fTrue : H) (b c p q σ : ℝ) (η : ℕ → Ω → F) (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
    (n mStar : ℕ)
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q) (h_σ : 0 < σ)
    (h_noise_memLp : ∀ k, MeasureTheory.MemLp (η k) 2 μ)
    (h_noise_meanZero : ∀ k, ∫ ω, η k ω ∂μ = 0)
    (h_noise_modeVariance : ∀ k i, i < k →
      ∫ ω,
        (inner ℝ ((S k).leftBasis ((S k).natIndex (h_length k) i) : F) (η k ω)) ^ 2 ∂μ =
          σ ^ 2 / (k : ℝ))
    (h_singularDecay : ∀ k, (S k).HasAlgebraicSingularValueSquareDecay (h_length k) c p)
    (h_fourierDecay : ∀ k,
      (S k).HasAlgebraicFourierCoefficientSquareDecay (h_length k) fTrue b q)
    (h_tsvd : IsTsvdReconstructionFamily K S h_length Rtsvd)
    (h_min : IsMinOn (expectedSqErrorObjective μ K Rtsvd fTrue η n) (admissibleIndexSet n) mStar)
    (hm_pos : 0 < mStar) (hm_lt : mStar < n),
    expectedSqErrorObjective μ K Rtsvd fTrue η n mStar -
        expectedSqErrorObjective μ K Rtsvd fTrue η n (mStar - 1) =
      -b * (mStar : ℝ) ^ (-q) + ((σ ^ 2) / (n : ℝ)) * (1 / c) * (mStar : ℝ) ^ p ∧
        -b * (mStar : ℝ) ^ (-q) + ((σ ^ 2) / (n : ℝ)) * (1 / c) * (mStar : ℝ) ^ p ≤ 0)

/- Proposition 7.15 (2). For the same interior minimizer `mStar`, the forward
discrete difference has the explicit Chapter 7 formula `(7.60)` and is
nonnegative. -/
#check (_root_.TsvdEstimation.forwardDiffNonneg :
  ∀ {Ω : Type u} [MeasurableSpace Ω] {H : Type v} {F : Type w}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (K : ℕ → H →L[ℝ] F) (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
    (h_length : ∀ n, (S n).length = ⊤)
    (fTrue : H) (b c p q σ : ℝ) (η : ℕ → Ω → F) (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
    (n mStar : ℕ)
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q) (h_σ : 0 < σ)
    (h_noise_memLp : ∀ k, MeasureTheory.MemLp (η k) 2 μ)
    (h_noise_meanZero : ∀ k, ∫ ω, η k ω ∂μ = 0)
    (h_noise_modeVariance : ∀ k i, i < k →
      ∫ ω,
        (inner ℝ ((S k).leftBasis ((S k).natIndex (h_length k) i) : F) (η k ω)) ^ 2 ∂μ =
          σ ^ 2 / (k : ℝ))
    (h_singularDecay : ∀ k, (S k).HasAlgebraicSingularValueSquareDecay (h_length k) c p)
    (h_fourierDecay : ∀ k,
      (S k).HasAlgebraicFourierCoefficientSquareDecay (h_length k) fTrue b q)
    (h_tsvd : IsTsvdReconstructionFamily K S h_length Rtsvd)
    (h_min : IsMinOn (expectedSqErrorObjective μ K Rtsvd fTrue η n) (admissibleIndexSet n) mStar)
    (hm_pos : 0 < mStar) (hm_lt : mStar < n),
    fwdDiff 1 (expectedSqErrorObjective μ K Rtsvd fTrue η n) mStar =
      -b * ((mStar + 1 : ℕ) : ℝ) ^ (-q) +
        ((σ ^ 2) / (n : ℝ)) * (1 / c) * ((mStar + 1 : ℕ) : ℝ) ^ p ∧
        0 ≤
          -b * ((mStar + 1 : ℕ) : ℝ) ^ (-q) +
            ((σ ^ 2) / (n : ℝ)) * (1 / c) * ((mStar + 1 : ℕ) : ℝ) ^ p)

/- Proposition 7.15 (3). The interior TSVD minimizer `mStar` lies above the
lower endpoint in the two-sided benchmark bound `(7.61)`. -/
#check (_root_.TsvdEstimation.optimalIndexLowerBound :
  ∀ {Ω : Type u} [MeasurableSpace Ω] {H : Type v} {F : Type w}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (K : ℕ → H →L[ℝ] F) (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
    (h_length : ∀ n, (S n).length = ⊤)
    (fTrue : H) (b c p q σ : ℝ) (η : ℕ → Ω → F) (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
    (n mStar : ℕ)
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q) (h_σ : 0 < σ)
    (h_noise_memLp : ∀ k, MeasureTheory.MemLp (η k) 2 μ)
    (h_noise_meanZero : ∀ k, ∫ ω, η k ω ∂μ = 0)
    (h_noise_modeVariance : ∀ k i, i < k →
      ∫ ω,
        (inner ℝ ((S k).leftBasis ((S k).natIndex (h_length k) i) : F) (η k ω)) ^ 2 ∂μ =
          σ ^ 2 / (k : ℝ))
    (h_singularDecay : ∀ k, (S k).HasAlgebraicSingularValueSquareDecay (h_length k) c p)
    (h_fourierDecay : ∀ k,
      (S k).HasAlgebraicFourierCoefficientSquareDecay (h_length k) fTrue b q)
    (h_tsvd : IsTsvdReconstructionFamily K S h_length Rtsvd)
    (h_min : IsMinOn (expectedSqErrorObjective μ K Rtsvd fTrue η n) (admissibleIndexSet n) mStar)
    (hm_pos : 0 < mStar) (hm_lt : mStar < n),
    -1 +
        (((1 / (b * c)) * ((σ ^ 2) / (n : ℝ))) ^ (-(1 / (p + q)))) ≤
      (mStar : ℝ))

/- Proposition 7.15 (4). The same interior TSVD minimizer `mStar` lies below
the upper endpoint in the two-sided benchmark bound `(7.61)`. -/
#check (_root_.TsvdEstimation.optimalIndexUpperBound :
  ∀ {Ω : Type u} [MeasurableSpace Ω] {H : Type v} {F : Type w}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (K : ℕ → H →L[ℝ] F) (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
    (h_length : ∀ n, (S n).length = ⊤)
    (fTrue : H) (b c p q σ : ℝ) (η : ℕ → Ω → F) (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
    (n mStar : ℕ)
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q) (h_σ : 0 < σ)
    (h_noise_memLp : ∀ k, MeasureTheory.MemLp (η k) 2 μ)
    (h_noise_meanZero : ∀ k, ∫ ω, η k ω ∂μ = 0)
    (h_noise_modeVariance : ∀ k i, i < k →
      ∫ ω,
        (inner ℝ ((S k).leftBasis ((S k).natIndex (h_length k) i) : F) (η k ω)) ^ 2 ∂μ =
          σ ^ 2 / (k : ℝ))
    (h_singularDecay : ∀ k, (S k).HasAlgebraicSingularValueSquareDecay (h_length k) c p)
    (h_fourierDecay : ∀ k,
      (S k).HasAlgebraicFourierCoefficientSquareDecay (h_length k) fTrue b q)
    (h_tsvd : IsTsvdReconstructionFamily K S h_length Rtsvd)
    (h_min : IsMinOn (expectedSqErrorObjective μ K Rtsvd fTrue η n) (admissibleIndexSet n) mStar)
    (hm_pos : 0 < mStar) (hm_lt : mStar < n),
    (mStar : ℝ) ≤
      (((1 / (b * c)) * ((σ ^ 2) / (n : ℝ))) ^ (-(1 / (p + q)))))

/- Companion to Proposition 7.15. The interior minimizer lies in the
one-step neighborhood of the canonical benchmark floor `optimalIndex b c p q σ
n`. -/
#check (_root_.TsvdEstimation.interiorMinimizer_le_optimalIndex_bounds :
  ∀ {Ω : Type u} [MeasurableSpace Ω] {H : Type v} {F : Type w}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (K : ℕ → H →L[ℝ] F) (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
    (h_length : ∀ n, (S n).length = ⊤)
    (fTrue : H) (b c p q σ : ℝ) (η : ℕ → Ω → F) (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
    (n mStar : ℕ)
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q) (h_σ : 0 < σ)
    (h_noise_memLp : ∀ k, MeasureTheory.MemLp (η k) 2 μ)
    (h_noise_meanZero : ∀ k, ∫ ω, η k ω ∂μ = 0)
    (h_noise_modeVariance : ∀ k i, i < k →
      ∫ ω,
        (inner ℝ ((S k).leftBasis ((S k).natIndex (h_length k) i) : F) (η k ω)) ^ 2 ∂μ =
          σ ^ 2 / (k : ℝ))
    (h_singularDecay : ∀ k, (S k).HasAlgebraicSingularValueSquareDecay (h_length k) c p)
    (h_fourierDecay : ∀ k,
      (S k).HasAlgebraicFourierCoefficientSquareDecay (h_length k) fTrue b q)
    (h_tsvd : IsTsvdReconstructionFamily K S h_length Rtsvd)
    (h_min : IsMinOn (expectedSqErrorObjective μ K Rtsvd fTrue η n) (admissibleIndexSet n) mStar)
    (hm_pos : 0 < mStar) (hm_lt : mStar < n),
    optimalIndex b c p q σ n - 1 ≤ mStar ∧ mStar ≤ optimalIndex b c p q σ n)

section SourceSpecializations

variable {Ω : Type u} [MeasurableSpace Ω]
variable {H : Type v} {F : Type w}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

variable (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
variable (K : ℕ → H →L[ℝ] F)
variable (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
variable (h_length : ∀ n, (S n).length = ⊤)
variable (fTrue : H) (b c p q σ : ℝ)
variable (η : ℕ → Ω → F)
variable (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
variable (n mStar : ℕ)
variable (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q) (h_σ : 0 < σ)
variable (h_noise_memLp : ∀ k, MeasureTheory.MemLp (η k) 2 μ)
variable (h_noise_meanZero : ∀ k, ∫ ω, η k ω ∂μ = 0)
variable
  (h_noise_modeVariance :
    ∀ k i,
      ∫ ω,
        (inner ℝ ((S k).leftBasis ((S k).natIndex (h_length k) i) : F) (η k ω)) ^ 2 ∂μ =
          σ ^ 2 / (k : ℝ))
variable
  (h_singularDecay :
    ∀ k, (S k).HasAlgebraicSingularValueSquareDecay (h_length k) c p)
variable
  (h_fourierDecay :
    ∀ k, (S k).HasAlgebraicFourierCoefficientSquareDecay (h_length k) fTrue b q)
variable (h_tsvd : IsTsvdReconstructionFamily K S h_length Rtsvd)
variable
  (h_min :
    IsMinOn
      (expectedSqErrorObjective μ K Rtsvd fTrue η n)
      (admissibleIndexSet n)
      mStar)
  (hm_pos : 0 < mStar)
  (hm_lt : mStar < n)

include h_b h_c h_p h_q h_σ h_noise_memLp h_noise_meanZero h_noise_modeVariance
  h_singularDecay h_fourierDecay h_tsvd

/-- Helper for Proposition 7.15: the consecutive TSVD errors differ only in the
current singular mode after extracting one common orthogonal remainder. -/
theorem backwardErrors_commonRemainder
    {m : ℕ} (hm : 0 < m) (ω : Ω) :
    ∃ r : H,
      inner ℝ ((S n).rightBasis ((S n).natIndex (h_length n) (m - 1)) : H) r = 0 ∧
      FilterRegularization.estimationError (Rtsvd n (m - 1)) (K n) fTrue (η n ω) =
        r +
          (-(inner ℝ ((S n).rightBasis ((S n).natIndex (h_length n) (m - 1)) : H) fTrue)) •
            ((S n).rightBasis ((S n).natIndex (h_length n) (m - 1)) : H) ∧
      FilterRegularization.estimationError (Rtsvd n m) (K n) fTrue (η n ω) =
        r +
          (((1 / (S n).singularValue ((S n).natIndex (h_length n) (m - 1))) *
              inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) (m - 1)) : F) (η n ω)) •
            ((S n).rightBasis ((S n).natIndex (h_length n) (m - 1)) : H)) := by
  exact backwardErrors_commonRemainder_of_perturbation h_tsvd n fTrue hm (η n ω)

/-- Helper for Proposition 7.15: the backward TSVD objective step is the
single-mode scalar increment from `(7.59)`. -/
theorem expectedSqErrorObjective_backwardStep_eq
    {m : ℕ} (hm : 0 < m) :
    expectedSqErrorObjective μ K Rtsvd fTrue η n m -
        expectedSqErrorObjective μ K Rtsvd fTrue η n (m - 1) =
      -b * (m : ℝ) ^ (-q) + ((σ ^ 2) / (n : ℝ)) * (1 / c) * (m : ℝ) ^ p := by
  exact expectedSqErrorObjective_backwardStep_eq_of_modeVariance h_tsvd n fTrue μ η b c p q σ
    hm (h_noise_memLp n) (h_noise_modeVariance n (m - 1))
    (h_singularDecay n) (h_fourierDecay n)

/-- Helper for Proposition 7.15: a nonpositive step expression forces the
benchmark upper bound from `(7.61)`. -/
theorem stepExpr_nonpos_implies_benchmarkUpper
    {x : ℝ} (hx_pos : 0 < x) (hn_pos : 0 < n)
    (h_step :
      -b * x ^ (-q) + ((σ ^ 2) / (n : ℝ)) * (1 / c) * x ^ p ≤ 0) :
    x ≤ (((1 / (b * c)) * ((σ ^ 2) / (n : ℝ))) ^ (-(1 / (p + q)))) := by
  exact le_benchmark_of_stepExpr_nonpos h_b h_c
    (add_pos (lt_trans zero_lt_one h_p) (lt_trans zero_lt_one h_q)) h_σ hx_pos hn_pos h_step

/-- Helper for Proposition 7.15: a nonnegative step expression forces the
benchmark lower bound from `(7.61)`. -/
theorem stepExpr_nonneg_implies_benchmarkLower
    {x : ℝ} (hx_pos : 0 < x) (hn_pos : 0 < n)
    (h_step :
      0 ≤ -b * x ^ (-q) + ((σ ^ 2) / (n : ℝ)) * (1 / c) * x ^ p) :
    (((1 / (b * c)) * ((σ ^ 2) / (n : ℝ))) ^ (-(1 / (p + q)))) ≤ x := by
  exact benchmark_le_of_stepExpr_nonneg h_b h_c
    (add_pos (lt_trans zero_lt_one h_p) (lt_trans zero_lt_one h_q)) h_σ hx_pos hn_pos h_step

include h_min hm_pos hm_lt

/-- Companion to Proposition 7.15. The interior minimizer lies in the
one-step neighborhood of the canonical benchmark floor `optimalIndex b c p q σ
n`. -/
theorem interiorMinimizer_eq_optimalIndex :
    optimalIndex b c p q σ n - 1 ≤ mStar ∧ mStar ≤ optimalIndex b c p q σ n := by
  exact interiorMinimizer_le_optimalIndex_bounds
    (μ := μ) (K := K) (S := S) (h_length := h_length) (fTrue := fTrue)
    (b := b) (c := c) (p := p) (q := q) (σ := σ) (η := η)
    (Rtsvd := Rtsvd) (n := n) (mStar := mStar)
    (h_b := h_b) (h_c := h_c) (h_p := h_p) (h_q := h_q) (h_σ := h_σ)
    (h_noise_memLp := h_noise_memLp) (h_noise_meanZero := h_noise_meanZero)
    (h_noise_modeVariance := fun k i _ => h_noise_modeVariance k i)
    (h_singularDecay := h_singularDecay) (h_fourierDecay := h_fourierDecay)
    (h_tsvd := h_tsvd) (h_min := h_min) (hm_pos := hm_pos) (hm_lt := hm_lt)

end SourceSpecializations

end TsvdEstimation

/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.SourceCondition
public import ReasLib.Analysis.InverseProblems.Tikhonov.DiscrepancyBenchmark
public import ReasLib.Analysis.SpecialFunctions.KernelMomentEvaluation
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Tikhonov discrepancy benchmarks

Theorem 7.27 uses nonsaturated, critical, and saturated benchmarks for the
Tikhonov discrepancy principle. The checks identify their formulas and the
associated residual and spectral source conditions.
-/

open scoped Topology

namespace TikhonovDiscrepancy

universe u v

/- vogel | Chap07.Theorem_7_27 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Theorem_7_27.Benchmark
At sufficiently large positive data sizes, the critical benchmark is positive,
lies on the small branch, and solves the logarithmic root equation at that data size.
-/
#check (_root_.TikhonovDiscrepancy.betaDiscrep_spec_largeIndex :
  ∀ (b c p σ : ℝ), 0 < b → 0 < c → 1 < p → 0 < σ →
    ∃ N : ℕ, ∀ n : ℕ+, N ≤ (n : ℕ) →
      0 < betaDiscrep b c p σ n ∧
        betaDiscrep b c p σ n ≤ Real.exp (-(p / (2 * p + 1))) ∧
        BetaDiscrepRootEquation b c p σ n (betaDiscrep b c p σ n))

/- Equation (7.90) divides the squared Euclidean residual by the positive sample
size. The parameter family also requires nonnegativity at every positive index.
The rate theorems use the independent renormalized scalar balance hypothesis
`SequenceModel.HasBalance` for the expected sequence model.
-/
#check (@_root_.TikhonovDiscrepancy.IsTikhonovDiscrepancyParameter :
  ∀ {H : Type u} {F : Type v}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup F] [NormedSpace ℝ F],
    (ℕ → H →L[ℝ] F) → (ℕ → F) → (ℕ → ℝ → F →L[ℝ] H) → ℝ → ℕ+ → ℝ → Prop)

#check (@_root_.TikhonovDiscrepancy.isTikhonovDiscrepancyParameter_iff :
  ∀ {H : Type u} {F : Type v}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : ℕ → H →L[ℝ] F) (d : ℕ → F) (Rtikh : ℕ → ℝ → F →L[ℝ] H)
    (σ : ℝ) (n : ℕ+) (α : ℝ),
    IsTikhonovDiscrepancyParameter K d Rtikh σ n α ↔
      ‖K n (Rtikh n α (d n)) - d n‖ ^ 2 / (n : ℝ) = σ ^ 2)

#check (@_root_.TikhonovDiscrepancy.IsTikhonovDiscrepancyParameterFamily :
  ∀ {H : Type u} {F : Type v}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup F] [NormedSpace ℝ F],
    (ℕ → H →L[ℝ] F) → (ℕ → F) → (ℕ → ℝ → F →L[ℝ] H) → ℝ → (ℕ → ℝ) → Prop)

#check (@_root_.TikhonovDiscrepancy.isTikhonovDiscrepancyParameterFamily_iff :
  ∀ {H : Type u} {F : Type v}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : ℕ → H →L[ℝ] F) (d : ℕ → F) (Rtikh : ℕ → ℝ → F →L[ℝ] H)
    (σ : ℝ) (alphaDiscrep : ℕ → ℝ),
    IsTikhonovDiscrepancyParameterFamily K d Rtikh σ alphaDiscrep ↔
      ∀ n : ℕ+, 0 ≤ alphaDiscrep n ∧
        IsTikhonovDiscrepancyParameter K d Rtikh σ n (alphaDiscrep n))

/- The squared adjoint source term `‖f_true‖_{K*}^2` is the totalized sum of the
weighted series from Remark 7.11, which divides squared generalized Fourier
coefficients by squared singular values. The family condition prescribes one
fixed value of this sum at every data size.
-/
#check (@_root_.TikhonovDiscrepancy.sourceConditionNormSq :
  ∀ {H : Type u} {F : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {K : H →L[ℝ] F} (S : ContinuousLinearMap.SingularSystem K),
    S.length = ⊤ → H → ℝ)

#check (@_root_.TikhonovDiscrepancy.sourceConditionNormSq_def :
  ∀ {H : Type u} {F : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {K : H →L[ℝ] F} (S : ContinuousLinearMap.SingularSystem K)
    (h_length : S.length = ⊤) (fTrue : H),
    sourceConditionNormSq S h_length fTrue =
      tsum (S.weightedSourceSeries h_length fTrue))

#check (@_root_.TikhonovDiscrepancy.HasSourceConditionNormSq :
  ∀ {H : Type u} {F : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {Kseq : ℕ → H →L[ℝ] F}
    (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (Kseq n)),
    (∀ n, (S n).length = ⊤) → H → ℝ → Prop)

#check (@_root_.TikhonovDiscrepancy.hasSourceConditionNormSq_iff :
  ∀ {H : Type u} {F : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {Kseq : ℕ → H →L[ℝ] F}
    (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (Kseq n))
    (h_length : ∀ n, (S n).length = ⊤) (fTrue : H) (normKStarSq : ℝ),
    HasSourceConditionNormSq S h_length fTrue normKStarSq ↔
      ∀ n, sourceConditionNormSq (S n) (h_length n) fTrue = normKStarSq)

/- Theorem 7.27(1) gives the nonsaturated formula. Part (3) gives the saturated
formula, whose coefficient uses the squared source term `normKStarSq`.
-/
#check (_root_.TikhonovDiscrepancy.nonsaturatedParameterBenchmark : (b c p q σ : ℝ) → ℕ → ℝ)

#check (_root_.TikhonovDiscrepancy.nonsaturatedParameterBenchmark_def :
  ∀ (b c p q σ : ℝ) (n : ℕ),
    nonsaturatedParameterBenchmark b c p q σ n =
      nonsaturatedConstant b c p q * ((σ ^ 2 / (n : ℝ)) ^ (p / (p + q))))

#check (_root_.TikhonovDiscrepancy.saturatedParameterBenchmark : (c p σ normKStarSq : ℝ) → ℕ → ℝ)

#check (_root_.TikhonovDiscrepancy.saturatedParameterBenchmark_def :
  ∀ (c p σ normKStarSq : ℝ) (n : ℕ),
    saturatedParameterBenchmark c p σ normKStarSq n =
      saturatedConstant c p normKStarSq * ((σ ^ 2 / (n : ℝ)) ^ (p / (2 * p + 1))))

/- The middle regime uses a logarithmic root equation with quadratic kernel moments. -/
#check (_root_.TikhonovDiscrepancy.BetaDiscrepRootEquation : (b c p σ : ℝ) → ℕ+ → ℝ → Prop)

#check (_root_.TikhonovDiscrepancy.betaDiscrepRootEquation_iff :
  ∀ (b c p σ : ℝ) (n : ℕ+) (β : ℝ),
    BetaDiscrepRootEquation b c p σ n β ↔
      -(β ^ ((2 * p + 1) / p)) * Real.log β =
        (σ ^ 2 / (n : ℝ)) * b⁻¹ * c ^ ((p + 1) / p) * p *
          (2 * KernelMoment.integral p 2 p + KernelMoment.integral p 2 0))

#check (@_root_.TikhonovDiscrepancy.betaDiscrepRootEquation_rhs_pos :
  ∀ {b c p σ : ℝ}, 0 < b → 0 < c → 1 < p → 0 < σ →
    ∀ n : ℕ+,
      0 < (σ ^ 2 / (n : ℝ)) * b⁻¹ * c ^ ((p + 1) / p) * p *
        (2 * KernelMoment.integral p 2 p + KernelMoment.integral p 2 0))

/- The positive-index benchmark is the infimum of the positive roots at the
same data size. Its natural-indexed extension uses this value at each positive
index and fills index zero with the value at index one.
-/
#check (_root_.TikhonovDiscrepancy.betaDiscrepAt : (b c p σ : ℝ) → ℕ+ → ℝ)

#check (_root_.TikhonovDiscrepancy.betaDiscrepAt_def :
  ∀ (b c p σ : ℝ) (n : ℕ+),
    betaDiscrepAt b c p σ n =
      sInf {β : ℝ | 0 < β ∧ BetaDiscrepRootEquation b c p σ n β})

#check (_root_.TikhonovDiscrepancy.betaDiscrep : (b c p σ : ℝ) → ℕ → ℝ)

#check (_root_.TikhonovDiscrepancy.betaDiscrep_def :
  ∀ (b c p σ : ℝ) (n : ℕ),
    betaDiscrep b c p σ n =
      if h : 0 < n then betaDiscrepAt b c p σ ⟨n, h⟩
      else betaDiscrepAt b c p σ ⟨1, by decide⟩)

#check (_root_.TikhonovDiscrepancy.betaDiscrep_eq_betaDiscrepAt :
  ∀ (b c p σ : ℝ) (n : ℕ+), betaDiscrep b c p σ n = betaDiscrepAt b c p σ n)

/- The critical profile is the negative product of the powered input and its
logarithm. For `p > 1` it is positive at the small-branch cutoff, strictly
increasing up to that cutoff, and below the identity near zero on the right.
-/
#check (_root_.TikhonovDiscrepancy.criticalProfile : (p β : ℝ) → ℝ)

#check (@_root_.TikhonovDiscrepancy.criticalProfileUpper_value_pos :
  ∀ {p : ℝ}, 1 < p → 0 < criticalProfile p (Real.exp (-(p / (2 * p + 1)))))

#check (@_root_.TikhonovDiscrepancy.criticalProfile_strictMonoOn_smallBranch :
  ∀ {p : ℝ}, 1 < p →
    StrictMonoOn (criticalProfile p) (Set.Ioc 0 (Real.exp (-(p / (2 * p + 1))))))

#check (@_root_.TikhonovDiscrepancy.criticalProfile_lt_self_eventually_small :
  ∀ {p : ℝ}, 1 < p →
    ∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Ioi 0), criticalProfile p x < x)

#check (_root_.TikhonovDiscrepancy.betaDiscrepAt_spec_largeIndex :
  ∀ (b c p σ : ℝ), 0 < b → 0 < c → 1 < p → 0 < σ →
    ∃ N : ℕ, ∀ n : ℕ+, N ≤ (n : ℕ) →
      0 < betaDiscrepAt b c p σ n ∧
        betaDiscrepAt b c p σ n ≤ Real.exp (-(p / (2 * p + 1))) ∧
        BetaDiscrepRootEquation b c p σ n (betaDiscrepAt b c p σ n))

#check (_root_.TikhonovDiscrepancy.betaDiscrep_eventually_pos :
  ∀ (b c p σ : ℝ), 0 < b → 0 < c → 1 < p → 0 < σ →
    ∀ᶠ n : ℕ in Filter.atTop, 0 < betaDiscrep b c p σ n)

#check (_root_.TikhonovDiscrepancy.betaDiscrep_tendsto_zero :
  ∀ (b c p σ : ℝ), 0 < b → 0 < c → 1 < p → 0 < σ →
    Filter.Tendsto (betaDiscrep b c p σ) Filter.atTop (nhds 0))

/- The critical benchmark predicate requires the root equation at every
positive index of the given sequence.
-/
#check (_root_.TikhonovDiscrepancy.IsCriticalBenchmark : (b c p σ : ℝ) → (ℕ → ℝ) → Prop)

#check (_root_.TikhonovDiscrepancy.isCriticalBenchmark_iff :
  ∀ (b c p σ : ℝ) (beta : ℕ → ℝ),
    IsCriticalBenchmark b c p σ beta ↔
      ∀ n : ℕ+, BetaDiscrepRootEquation b c p σ n (beta n))

end TikhonovDiscrepancy

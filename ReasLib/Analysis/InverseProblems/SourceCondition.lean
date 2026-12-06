/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
-/

module

public import ReasLib.Analysis.InverseProblems.SingularFourierDecay
public import ReasLib.Analysis.InverseProblems.SingularValueDecay
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import ReasLib.Analysis.InverseProblems.AdjointRange
import Mathlib.Analysis.PSeries
import Mathlib.Data.PNat.Equiv
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Spectral source conditions

The weighted source series divides each squared right singular coefficient by the
corresponding squared singular value. For vectors orthogonal to the kernel,
summability characterizes membership in the range of the adjoint. If squared
singular values and squared coefficients obey exact power laws with exponents
`p` and `q` and the coefficient prefactor is nonzero, summability holds exactly
when `q > p + 1`.

The module also defines the associated squared source quantities as series sums,
using inverse squares for the adjoint source condition and inverse fourth powers
for the normal operator source quantity.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 7.
-/

public section

noncomputable section

namespace TikhonovEstimation

universe u v

variable {H : Type u} {F : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- The spectral source series for `K* K` divides the squared generalized Fourier
coefficients of `fTrue` by the fourth powers of the singular values of the infinite system `S`. -/
@[expose] def adjointCompSourceSeries
    {K : H →L[ℝ] F}
    (S : ContinuousLinearMap.SingularSystem K)
    (h_length : S.length = ⊤) (fTrue : H) : ℕ+ → ℝ :=
  fun i ↦
    S.generalizedFourierCoefficientSequence h_length fTrue i ^ 2 /
      (S.singularValueSequence h_length i ^ 4)

/-- At positive index `i`, the spectral source term is the squared generalized Fourier
coefficient of `fTrue` divided by the fourth power of the singular value. -/
@[simp] theorem adjointCompSourceSeries_apply
    {K : H →L[ℝ] F}
    (S : ContinuousLinearMap.SingularSystem K)
    (h_length : S.length = ⊤) (fTrue : H) (i : ℕ+) :
    adjointCompSourceSeries S h_length fTrue i =
      S.generalizedFourierCoefficientSequence h_length fTrue i ^ 2 /
        (S.singularValueSequence h_length i ^ 4) :=
  rfl

/-- The squared `K* K` spectral source term is the totalized sum of the squared generalized
Fourier coefficients weighted by the inverse fourth powers of the singular values. -/
@[expose] def adjointCompSourceNormSq
    {K : H →L[ℝ] F}
    (S : ContinuousLinearMap.SingularSystem K)
    (h_length : S.length = ⊤) (fTrue : H) : ℝ :=
  tsum (adjointCompSourceSeries S h_length fTrue)

/-- The squared spectral source term equals the totalized sum of the fourth-power-weighted series. -/
@[simp] theorem adjointCompSourceNormSq_def
    {K : H →L[ℝ] F}
    (S : ContinuousLinearMap.SingularSystem K)
    (h_length : S.length = ⊤) (fTrue : H) :
    adjointCompSourceNormSq S h_length fTrue =
      tsum (adjointCompSourceSeries S h_length fTrue) :=
  rfl

end TikhonovEstimation

namespace TikhonovDiscrepancy

universe u v

variable {H : Type u} {F : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
variable {K : H →L[ℝ] F}

/-- The squared spectral source term `‖f_true‖_{K*}^2` for an infinite singular system
is the totalized sum of squared Fourier coefficients weighted by inverse squared singular values. -/
@[expose]
def sourceConditionNormSq
    (S : ContinuousLinearMap.SingularSystem K)
    (h_length : S.length = ⊤) (fTrue : H) : ℝ :=
  tsum (S.weightedSourceSeries h_length fTrue)

/-- The defining formula for `sourceConditionNormSq`. -/
theorem sourceConditionNormSq_def
    (S : ContinuousLinearMap.SingularSystem K)
    (h_length : S.length = ⊤) (fTrue : H) :
    sourceConditionNormSq S h_length fTrue =
      tsum (S.weightedSourceSeries h_length fTrue) := by
  -- Unfold the source-condition scalar.
  rfl

/-- A prescribed squared spectral source norm `normKStarSq` agrees with the
weighted singular-system sum for `fTrue` at every natural index. -/
@[expose]
def HasSourceConditionNormSq
    {Kseq : ℕ → H →L[ℝ] F}
    (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (Kseq n))
    (h_length : ∀ n, (S n).length = ⊤) (fTrue : H) (normKStarSq : ℝ) : Prop :=
  ∀ n, sourceConditionNormSq (S n) (h_length n) fTrue = normKStarSq

/-- The defining pointwise characterization of `HasSourceConditionNormSq`. -/
theorem hasSourceConditionNormSq_iff
    {Kseq : ℕ → H →L[ℝ] F}
    (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (Kseq n))
    (h_length : ∀ n, (S n).length = ⊤) (fTrue : H) (normKStarSq : ℝ) :
    HasSourceConditionNormSq S h_length fTrue normKStarSq ↔
      ∀ n, sourceConditionNormSq (S n) (h_length n) fTrue = normKStarSq := by
  -- The fixed-source scalar owner is definitionally pointwise.
  rfl

end TikhonovDiscrepancy

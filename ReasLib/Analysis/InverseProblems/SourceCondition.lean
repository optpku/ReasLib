/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InverseProblems.SingularFourierDecay
public import ReasLib.Analysis.InverseProblems.SingularValueDecay
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import ReasLib.Analysis.InverseProblems.AdjointRange
import Mathlib.Analysis.PSeries
import Mathlib.Data.PNat.Equiv
import Mathlib.Tactic.Ring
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

open scoped BigOperators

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

/-- The two algebraic decay laws identify the `K* K` source-series term
with `(b / c²) * i ^ (2p - q)`. -/
theorem adjointCompSourceSeries_eq_of_algebraicDecay
    {K : H →L[ℝ] F}
    (S : ContinuousLinearMap.SingularSystem K) (h_length : S.length = ⊤) (fTrue : H)
    {b c p q : ℝ}
    (h_singular : S.HasAlgebraicSingularValueSquareDecay h_length c p)
    (h_fourier : S.HasAlgebraicFourierCoefficientSquareDecay h_length fTrue b q) (i : ℕ+) :
    adjointCompSourceSeries S h_length fTrue i = (b / c ^ 2) * (i : ℝ) ^ (2 * p - q) := by
  have hi : 0 < (i : ℝ) := by exact_mod_cast i.2
  have hfour : S.singularValueSequence h_length i ^ 4 =
      (c * (i : ℝ) ^ (-p)) ^ (2 : ℕ) := by
    calc
      _ = (S.singularValueSequence h_length i ^ 2) ^ (2 : ℕ) := by ring
      _ = _ := by rw [h_singular i]
  rw [adjointCompSourceSeries_apply, h_fourier i, hfour, mul_pow,
    Real.rpow_neg hi.le p, inv_pow, div_mul_eq_div_div, div_inv_eq_mul]
  calc
    _ = (b / c ^ 2) * (((i : ℝ) ^ (-q) * (i : ℝ) ^ p) * (i : ℝ) ^ p) := by ring
    _ = _ := by
      rw [← Real.rpow_add hi, ← Real.rpow_add hi]
      congr 1
      congr 1
      ring

/-- Under the two exact algebraic decay laws, the squared `K* K` spectral source
quantity equals `b / c²` times the totalized sum of `(k + 1) ^ (2p - q)`. -/
theorem adjointCompSourceNormSq_eq_of_algebraicDecay
    {K : H →L[ℝ] F}
    (S : ContinuousLinearMap.SingularSystem K) (h_length : S.length = ⊤) (fTrue : H)
    {b c p q : ℝ}
    (h_singular : S.HasAlgebraicSingularValueSquareDecay h_length c p)
    (h_fourier : S.HasAlgebraicFourierCoefficientSquareDecay h_length fTrue b q) :
    adjointCompSourceNormSq S h_length fTrue =
      (b / c ^ 2) * ∑' k : ℕ, ((k : ℝ) + 1) ^ (2 * p - q) := by
  have hterm :=
    adjointCompSourceSeries_eq_of_algebraicDecay S h_length fTrue h_singular h_fourier
  rw [adjointCompSourceNormSq_def]
  rw [show adjointCompSourceSeries S h_length fTrue =
    (fun i : ℕ+ ↦ (b / c ^ 2) * (i : ℝ) ^ (2 * p - q)) from funext hterm]
  rw [tsum_mul_left]
  congr 1
  simpa using (Equiv.pnatEquivNat.tsum_eq
    (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ)) ^ (2 * p - q)))

/-- Under exact algebraic decay of the squared singular values and Fourier
coefficients, the strict saturation inequality `2p - q < -1` makes the inverse
fourth-power source series summable. -/
theorem adjointCompSourceSeries_summable_of_saturation
    {K : H →L[ℝ] F}
    (S : ContinuousLinearMap.SingularSystem K) (h_length : S.length = ⊤) (fTrue : H)
    {b c p q : ℝ}
    (h_singular : S.HasAlgebraicSingularValueSquareDecay h_length c p)
    (h_fourier : S.HasAlgebraicFourierCoefficientSquareDecay h_length fTrue b q)
    (hs : 2 * p - q < -1) :
    Summable (adjointCompSourceSeries S h_length fTrue) := by
  have hsum : Summable (fun i : ℕ+ ↦ (i : ℝ) ^ (2 * p - q)) := by
    simpa only [Function.comp_def] using
      (Real.summable_nat_rpow.2 hs).comp_injective PNat.coe_injective
  exact (hsum.mul_left (b / c ^ 2)).congr
    (fun i ↦
      (adjointCompSourceSeries_eq_of_algebraicDecay S h_length fTrue h_singular h_fourier i).symm)

/-- Strict positivity of the totalized squared adjoint source norm forces the
series of squared Fourier coefficients weighted by inverse fourth powers of singular values to be summable. -/
lemma adjointCompSourceSeries_summable_of_normSq_pos
    {K : H →L[ℝ] F}
    (S : ContinuousLinearMap.SingularSystem K) (h_length : S.length = ⊤) (fTrue : H)
    (h_norm_pos : 0 < adjointCompSourceNormSq S h_length fTrue) :
    Summable (adjointCompSourceSeries S h_length fTrue) := by
  by_contra h_not_summable
  have h_norm_zero :
      adjointCompSourceNormSq S h_length fTrue = 0 := by
    rw [adjointCompSourceNormSq_def]
    exact tsum_eq_zero_of_not_summable h_not_summable
  -- A positive series sum cannot coincide with the nonsummable fallback value `0`.
  exact (ne_of_gt h_norm_pos) h_norm_zero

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

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InverseProblems.Tikhonov.DiscrepancyAsymptotics
public import ReasLib.Analysis.InverseProblems.SourceCondition
import Mathlib.Data.PNat.Equiv
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Spectral Tikhonov discrepancy rates

Exact algebraic spectral decay identifies the squared adjoint source norm with
the scalar power-law series. Under the renormalized spectral balance, this
identification yields the saturated parameter rate alongside the nonsaturated
and critical rates.
-/

public section

noncomputable section

namespace TikhonovDiscrepancy

universe u v

section

variable {H : Type u} {F : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- For an infinite singular system with exact algebraic square decay of its
singular values and target Fourier coefficients, the squared adjoint source
norm equals the totalized power-law series of exponent `p - q`. -/
lemma sourceConditionNormSq_eq_sequenceSource
    {K : H →L[ℝ] F} (S : ContinuousLinearMap.SingularSystem K)
    (h_length : S.length = ⊤) (fTrue : H) {b c p q : ℝ}
    (h_singularDecay : S.HasAlgebraicSingularValueSquareDecay h_length c p)
    (h_fourierDecay : S.HasAlgebraicFourierCoefficientSquareDecay h_length fTrue b q) :
    sourceConditionNormSq S h_length fTrue = SequenceModel.source b c p q := by
  rw [sourceConditionNormSq_def, SequenceModel.source, ← tsum_mul_left]
  calc
    _ = ∑' i : ℕ+, (b / c) * (i : ℝ) ^ (p - q) := by
      apply tsum_congr
      intro i
      have hi : 0 < (i : ℝ) := by exact_mod_cast i.2
      rw [ContinuousLinearMap.SingularSystem.weightedSourceSeries_apply,
        h_fourierDecay i, h_singularDecay i, mul_div_mul_comm, ← Real.rpow_sub hi]
      congr 2
      ring
    _ = _ := by
      simpa using (Equiv.pnatEquivNat.tsum_eq
        (fun k : ℕ ↦ (b / c) * (((k + 1 : ℕ) : ℝ) ^ (p - q))))

variable (K : ℕ → H →L[ℝ] F)
variable (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
variable (h_length : ∀ n, (S n).length = ⊤)
variable (fTrue : H) (b c p q σ : ℝ) (alphaDiscrep : ℕ → ℝ) (normKStarSq : ℝ)

/-- In the saturated regime `p - q < -1`, the exact renormalized balance with
positive scales and noise amplitude and `p, q > 1` gives the saturated
parameter benchmark. Exact spectral decay at index zero identifies its
coefficient's positive squared adjoint source norm with the scalar source
series. -/
theorem isEquivalent_saturated
    (h_balance : SequenceModel.HasBalance b c p q σ alphaDiscrep)
    (h_singularDecay : (S 0).HasAlgebraicSingularValueSquareDecay (h_length 0) c p)
    (h_fourierDecay : (S 0).HasAlgebraicFourierCoefficientSquareDecay (h_length 0) fTrue b q)
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q)
    (h_σ : 0 < σ) (h_saturated : p - q < -1)
    (h_sourceConditionNormSq : HasSourceConditionNormSq S h_length fTrue normKStarSq)
    (h_normKStarSq_pos : 0 < normKStarSq) :
    Asymptotics.IsEquivalent Filter.atTop alphaDiscrep
      (saturatedParameterBenchmark c p σ normKStarSq) := by
  have hsource : SequenceModel.source b c p q = normKStarSq :=
    (sourceConditionNormSq_eq_sequenceSource (S 0) (h_length 0) fTrue
      h_singularDecay h_fourierDecay).symm.trans
      ((hasSourceConditionNormSq_iff S h_length fTrue normKStarSq).mp h_sourceConditionNormSq 0)
  exact SequenceModel.saturated h_b h_c h_p h_q h_σ h_saturated h_balance
    hsource h_normKStarSq_pos

/-- The three discrepancy-parameter asymptotic equivalents along the natural numbers,
using the nonsaturated power, critical logarithmic root, and saturated power benchmarks. -/
def ParameterAsymptotics : Prop :=
  (p - q > -1 →
      Asymptotics.IsEquivalent Filter.atTop alphaDiscrep
        (nonsaturatedParameterBenchmark b c p q σ)) ∧
    (p - q = -1 →
      Asymptotics.IsEquivalent Filter.atTop alphaDiscrep
        (betaDiscrep b c p σ)) ∧
    (p - q < -1 →
      Asymptotics.IsEquivalent Filter.atTop alphaDiscrep
        (saturatedParameterBenchmark c p σ normKStarSq))

/-- The discrepancy parameter sequence satisfies `ParameterAsymptotics` exactly
when it is asymptotically equivalent along the natural numbers to the nonsaturated
power benchmark for `p - q > -1`, the critical logarithmic root for `p - q = -1`,
and the saturated power benchmark for `p - q < -1`. -/
theorem parameterAsymptotics_iff :
    ParameterAsymptotics b c p q σ alphaDiscrep normKStarSq ↔
      (p - q > -1 →
        Asymptotics.IsEquivalent Filter.atTop alphaDiscrep
          (nonsaturatedParameterBenchmark b c p q σ)) ∧
      (p - q = -1 →
        Asymptotics.IsEquivalent Filter.atTop alphaDiscrep
          (betaDiscrep b c p σ)) ∧
      (p - q < -1 →
        Asymptotics.IsEquivalent Filter.atTop alphaDiscrep
          (saturatedParameterBenchmark c p σ normKStarSq)) := by
  rfl

/-- The exact renormalized power-law discrepancy balance on the tail gives
the three parameter asymptotic equivalents for positive `b`, `c` and `σ`
and `p, q > 1`. The squared singular values and target Fourier coefficients
have exact algebraic decay at index zero. Only the saturated regime requires
a common positive squared adjoint source norm across the family. -/
theorem parameterAsymptotics
    (h_balance : SequenceModel.HasBalance b c p q σ alphaDiscrep)
    (h_singularDecay : (S 0).HasAlgebraicSingularValueSquareDecay (h_length 0) c p)
    (h_fourierDecay : (S 0).HasAlgebraicFourierCoefficientSquareDecay (h_length 0) fTrue b q)
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q)
    (h_σ : 0 < σ)
    (h_sourceConditionNormSq : p - q < -1 →
      HasSourceConditionNormSq S h_length fTrue normKStarSq)
    (h_normKStarSq_pos : p - q < -1 → 0 < normKStarSq) :
    ParameterAsymptotics b c p q σ alphaDiscrep normKStarSq := by
  refine ⟨?_, ?_, ?_⟩
  · intro hs
    exact SequenceModel.nonsaturated h_b h_c h_p h_q h_σ hs h_balance
  · intro hs
    exact SequenceModel.critical h_b h_c h_p h_q h_σ hs h_balance
  · intro hs
    exact isEquivalent_saturated K S h_length fTrue b c p q σ alphaDiscrep normKStarSq
      h_balance h_singularDecay h_fourierDecay h_b h_c h_p h_q h_σ hs
      (h_sourceConditionNormSq hs) (h_normKStarSq_pos hs)

end

end TikhonovDiscrepancy

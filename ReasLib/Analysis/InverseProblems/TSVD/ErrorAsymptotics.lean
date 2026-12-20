/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.SumIntegralComparisons
public import ReasLib.Analysis.PSeries.TailAsymptotic
public import ReasLib.Analysis.InverseProblems.TSVD.OptimalIndexScales
public import ReasLib.Analysis.InverseProblems.TSVD.Asymptotics
public import ReasLib.Analysis.InverseProblems.TSVD.SpectralError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Error asymptotics for truncated singular value decomposition

Power-sum and strict-tail equivalents give the leading scalar bias and variance
along cutoffs asymptotic to a real profile. At the optimal index or its predecessor,
the spectral error has this same power-law term together with the squared nullspace
component.
-/

public section

open Filter Asymptotics
open scoped Topology BigOperators

namespace TsvdEstimation

/-- For positive `b, p` and `q > 1`, a cutoff asymptotic to a nonnegative,
divergent real profile `M` gives a scalar error with leading power `M ^ (1 - q)`.
The strict tail is weighted by `b` and the retained sum by `b / M ^ (p + q)`.
Their leading coefficients add to `b * (1 / (q - 1) + 1 / (p + 1))`. -/
theorem scalarError_isEquivalent {b p q : ℝ} (hb : 0 < b) (hp : 0 < p) (hq : 1 < q)
    {M : ℕ → ℝ} (hMnonneg : ∀ n, 0 ≤ M n) (hMtop : Tendsto M atTop atTop)
    {m : ℕ → ℕ} (hmeq : IsEquivalent atTop (fun n ↦ (m n : ℝ)) M) :
    IsEquivalent atTop
      (fun n ↦ b * (∑' k : ℕ, ((k + m n + 1 : ℕ) : ℝ) ^ (-q)) +
        (b / (M n) ^ (p + q)) * ∑ k ∈ Finset.range (m n), ((k : ℝ) + 1) ^ p)
      (fun n ↦ b * (1 / (q - 1) + 1 / (p + 1)) * (M n) ^ (1 - q)) := by
  have hmtop : Tendsto m atTop atTop :=
    tendsto_natCast_atTop_iff.1 (hmeq.tendsto_atTop_iff.2 hMtop)
  have htail : IsEquivalent atTop
      (fun n ↦ ∑' k : ℕ, ((k + m n + 1 : ℕ) : ℝ) ^ (-q))
      (fun n ↦ (M n) ^ (1 - q) / (q - 1)) := by
    change IsEquivalent atTop (fun n ↦ Real.rpowTail q (m n))
      (fun n ↦ (M n) ^ (1 - q) / (q - 1))
    exact ((Real.rpowTail_isEquivalent hq).comp_tendsto hmtop).trans
      ((hmeq.rpow hMnonneg).div IsEquivalent.refl)
  have hsum : IsEquivalent atTop
      (fun n ↦ ∑ k ∈ Finset.range (m n), ((k : ℝ) + 1) ^ p)
      (fun n ↦ (M n) ^ (p + 1) / (p + 1)) :=
    ((Real.sum_range_succ_rpow_isEquivalent hp).comp_tendsto hmtop).trans
      ((hmeq.rpow hMnonneg).div IsEquivalent.refl)
  have hnoise : IsEquivalent atTop
      (fun n ↦ (b / (M n) ^ (p + q)) * ∑ k ∈ Finset.range (m n), ((k : ℝ) + 1) ^ p)
      (fun n ↦ b * (M n) ^ (1 - q) / (p + 1)) := by
    apply (IsEquivalent.refl.mul hsum).trans_eventuallyEq
    filter_upwards [hMtop.eventually (eventually_gt_atTop (0 : ℝ))] with n hn
    dsimp only [Pi.mul_apply]
    have heq : (M n) ^ (p + 1) / (M n) ^ (p + q) = (M n) ^ (1 - q) := by
      rw [← Real.rpow_sub hn]
      congr 1
      ring
    calc
      _ = b * ((M n) ^ (p + 1) / (M n) ^ (p + q)) / (p + 1) := by ring
      _ = _ := by rw [heq]
  have hbias := (IsEquivalent.refl (u := fun _ : ℕ ↦ b)).mul htail
  have hall := IsEquivalent.add_add_of_nonneg
    (fun n ↦ mul_nonneg hb.le (div_nonneg (Real.rpow_nonneg (hMnonneg n) _) (by linarith)))
    (fun n ↦ div_nonneg (mul_nonneg hb.le (Real.rpow_nonneg (hMnonneg n) _)) (by linarith))
    hbias hnoise
  apply hall.trans_eventuallyEq
  exact Eventually.of_forall (fun n ↦ by dsimp; ring)

/-- For positive `b, c, σ` and `p, q > 1`, the scalar bias and variance at a cutoff
eventually equal to the optimal index or its predecessor have leading term
`optimalErrorConstant b c p q * (σ ^ 2 / n) ^ ((q - 1) / (p + q))`. -/
theorem scalarError_isEquivalent_of_optimalIndexWindow {b c p q σ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hp : 1 < p) (hq : 1 < q) (hσ : 0 < σ)
    {m : ℕ → ℕ} (hwindow : ∀ᶠ n in atTop,
      m n = optimalIndex b c p q σ n ∨ m n + 1 = optimalIndex b c p q σ n) :
    IsEquivalent atTop
      (fun n ↦ b * (∑' k : ℕ, ((k + m n + 1 : ℕ) : ℝ) ^ (-q)) +
        (σ ^ 2 / ((n : ℝ) * c)) * ∑ k ∈ Finset.range (m n), ((k : ℝ) + 1) ^ p)
      (fun n ↦ optimalErrorConstant b c p q * (σ ^ 2 / (n : ℝ)) ^ ((q - 1) / (p + q))) := by
  have h := scalarError_isEquivalent hb (by linarith : 0 < p) hq
    (M := optimalIndexProfile b c p q σ) (by intro n; rw [optimalIndexProfile_def]; positivity)
    (optimalIndexProfile_tendstoAtTop b c p q σ hb hc hp hq hσ)
    (optimalIndexWindow_isEquivalent_profile hb hc hp hq hσ hwindow)
  apply (h.congr_left ?_).trans_eventuallyEq ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    rw [optimalIndexProfile_noiseScale hb hc (by linarith : 0 < p + q) hσ hn]
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact optimalIndexProfile_errorScale hb hc hp hq hσ hn

/-- For positive `b, c, σ` and `p, q > 1`, the expected squared TSVD estimation
error along a cutoff eventually equal to the optimal index or its predecessor is
asymptotically equivalent to the optimal error benchmark, including the squared
nullspace component. This uses exact algebraic square decay of the singular values
and Fourier coefficients, square-integrable noise, and eventual noise second
moments `σ ^ 2 / n` for the retained modes. -/
theorem expectedSqErrorAlong_isEquivalent_of_optimalIndexWindow
    {H F Ω : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (K : ℕ → H →L[ℝ] F)
    (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
    (hlen : ∀ n, (S n).length = ⊤) (f : H) {b c p q σ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hp : 1 < p) (hq : 1 < q) (hσ : 0 < σ)
    (η : ℕ → Ω → F) (R : ℕ → ℕ → F →L[ℝ] H)
    (hR : IsTsvdReconstructionFamily K S hlen R)
    (hLp : ∀ n, MeasureTheory.MemLp (η n) 2 μ)
    (hs : ∀ n, (S n).HasAlgebraicSingularValueSquareDecay (hlen n) c p)
    (hf : ∀ n, (S n).HasAlgebraicFourierCoefficientSquareDecay (hlen n) f b q)
    {m : ℕ → ℕ}
    (hvar : ∀ᶠ n in atTop, ∀ i < m n, ∫ ω,
      (inner ℝ ((S n).leftBasis ((S n).natIndex (hlen n) i) : F) (η n ω)) ^ 2 ∂μ =
        σ ^ 2 / (n : ℝ))
    (hwindow : ∀ᶠ n in atTop,
      m n = optimalIndex b c p q σ n ∨ m n + 1 = optimalIndex b c p q σ n) :
    IsEquivalent atTop (expectedSqErrorAlong μ K R f η m)
      (optimalErrorBenchmark K f b c p q σ) := by
  have hcpos : 0 < optimalErrorConstant b c p q := by
    rw [optimalErrorConstant_def]
    apply mul_pos (div_pos (by linarith) (mul_pos (by linarith) (by linarith)))
    exact Real.rpow_pos_of_pos (div_pos (Real.rpow_pos_of_pos hb _) (Real.rpow_pos_of_pos hc _)) _
  have herr := scalarError_isEquivalent_of_optimalIndexWindow hb hc hp hq hσ hwindow
  have h := IsEquivalent.add_add_of_nonneg
    (fun n ↦ sq_nonneg ‖FilterRegularization.nullspaceComponent (K n) f‖)
    (fun n ↦ mul_nonneg hcpos.le (Real.rpow_nonneg (by positivity) _))
    (IsEquivalent.refl (u := fun n ↦ ‖FilterRegularization.nullspaceComponent (K n) f‖ ^ 2)) herr
  apply (h.congr_left ?_).trans_eventuallyEq ?_
  · filter_upwards [hvar] with n hn
    rw [expectedSqErrorAlong_apply,
      expectedSqErrorObjective_eq_nullspace_add_tail_add_sum μ K S hlen f hq η R hR hLp hs hf hn] <;>
      rfl
  · exact Eventually.of_forall (fun n ↦ (optimalErrorBenchmark_apply K f b c p q σ n).symm)

end TsvdEstimation

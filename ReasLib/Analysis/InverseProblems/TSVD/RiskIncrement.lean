/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L2Space
public import ReasLib.Analysis.InverseProblems.SingularFourierDecay
public import ReasLib.Analysis.InverseProblems.SingularValueDecay
public import ReasLib.Analysis.InverseProblems.TSVD.Objective
public import ReasLib.Analysis.InverseProblems.TSVD.Reconstruction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# One-mode changes in TSVD estimation risk

Adding a singular mode removes the squared right singular coefficient of
the signal from the error and adds the squared left singular coefficient
of the noise divided by the squared singular value. For square-integrable
noise the expected increment uses the noise coefficient's second moment.
Exact algebraic decay and a mode second moment of `σ² / n` give power-law
formulas for the backward and forward differences of the estimation risk.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 7.
-/

public section

noncomputable section

namespace TsvdEstimation

universe u v w

variable {H : Type v} {F : Type w}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

variable {K : ℕ → H →L[ℝ] F}
variable {S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n)}
variable {h_length : ∀ n, (S n).length = ⊤}
variable {Rtsvd : ℕ → ℕ → F →L[ℝ] H}
variable (h_tsvd : IsTsvdReconstructionFamily K S h_length Rtsvd) (n : ℕ)

variable (fTrue : H)

/-- Dividing the left singular coefficient of the exact datum by the singular
value recovers the corresponding right singular coefficient of the signal. -/
private theorem stepMode_signalCoefficient_eq
    {m : ℕ} :
    (1 / (S n).singularValue ((S n).natIndex (h_length n) (m - 1))) *
        inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) (m - 1)) : F) ((K n) fTrue) =
      inner ℝ ((S n).rightBasis ((S n).natIndex (h_length n) (m - 1)) : H) fTrue := by
  let j : (S n).Index := (S n).natIndex (h_length n) (m - 1)
  have hs_ne : (S n).singularValue j ≠ 0 := ne_of_gt ((S n).singularValue_pos j)
  have hcoeff :
      inner ℝ ((S n).leftBasis j : F) ((K n) fTrue) =
        (S n).singularValue j * inner ℝ ((S n).rightBasis j : H) fTrue := by
    -- Move `K n` across the inner product and use the singular-system adjoint identity.
    rw [← ContinuousLinearMap.adjoint_inner_left (K n) fTrue ((S n).leftBasis j : F),
      (S n).adjoint_map_left j, real_inner_smul_left]
    simp
  have hmain :
      (1 / (S n).singularValue j) * inner ℝ ((S n).leftBasis j : F) ((K n) fTrue) =
        inner ℝ ((S n).rightBasis j : H) fTrue := by
    rw [hcoeff]
    field_simp [hs_ne]
  simpa [j] using hmain

include h_tsvd

/-- The predecessor TSVD error has right singular coefficient equal to the
negative signal coefficient in the newly added mode. -/
private theorem previousError_stepModeCoefficient_eq_negSignal
    {m : ℕ} (hm : 0 < m) (noise : F) :
    inner ℝ ((S n).rightBasis ((S n).natIndex (h_length n) (m - 1)) : H)
      (FilterRegularization.estimationError (Rtsvd n (m - 1)) (K n) fTrue noise) =
      -inner ℝ ((S n).rightBasis ((S n).natIndex (h_length n) (m - 1)) : H) fTrue := by
  let j : (S n).Index := (S n).natIndex (h_length n) (m - 1)
  let u : H := ((S n).rightBasis j : H)
  have hprev_zero :
      inner ℝ u (Rtsvd n (m - 1) ((K n) fTrue + noise)) = 0 := by
    -- The predecessor truncation never contains the newly added singular mode.
    simpa [j, u] using
      (inner_stepMode_reconstructionPrev_eq_zero h_tsvd n (m := m)
        hm ((K n) fTrue + noise))
  -- Expand the error and use the vanishing predecessor coefficient.
  rw [FilterRegularization.estimationError_def, inner_sub_right, hprev_zero, zero_sub]

/-- At a positive cutoff, the two consecutive TSVD errors share a remainder
orthogonal to the new mode. Their coefficients in that mode are the negative
signal coefficient and the perturbation coefficient divided by the singular value. -/
theorem backwardErrors_commonRemainder_of_perturbation
    {m : ℕ} (hm : 0 < m) (noise : F) :
    ∃ r : H,
      inner ℝ ((S n).rightBasis ((S n).natIndex (h_length n) (m - 1)) : H) r = 0 ∧
      FilterRegularization.estimationError (Rtsvd n (m - 1)) (K n) fTrue noise =
        r +
          (-(inner ℝ ((S n).rightBasis ((S n).natIndex (h_length n) (m - 1)) : H) fTrue)) •
            ((S n).rightBasis ((S n).natIndex (h_length n) (m - 1)) : H) ∧
      FilterRegularization.estimationError (Rtsvd n m) (K n) fTrue noise =
        r +
          (((1 / (S n).singularValue ((S n).natIndex (h_length n) (m - 1))) *
              inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) (m - 1)) : F) noise) •
            ((S n).rightBasis ((S n).natIndex (h_length n) (m - 1)) : H)) := by
  let j : (S n).Index := (S n).natIndex (h_length n) (m - 1)
  let u : H := ((S n).rightBasis j : H)
  let v : F := ((S n).leftBasis j : F)
  let a : ℝ := inner ℝ u fTrue
  let ξ : ℝ := (1 / (S n).singularValue j) * inner ℝ v noise
  let ePrev : H :=
    FilterRegularization.estimationError (Rtsvd n (m - 1)) (K n) fTrue noise
  let r : H := ePrev + a • u
  refine ⟨r, ?_, ?_, ?_⟩
  ·
    have hu_norm : ‖u‖ = 1 := by
      simpa [u] using (S n).rightBasis.orthonormal.norm_eq_one j
    have huu : inner ℝ u u = 1 := by
      rw [real_inner_self_eq_norm_sq, hu_norm]
      norm_num
    -- The common remainder is orthogonal to the new mode by construction.
    calc
      inner ℝ u r = inner ℝ u ePrev + inner ℝ u (a • u) := by
        simp [r, inner_add_right]
      _ = -a + a * inner ℝ u u := by
        rw [previousError_stepModeCoefficient_eq_negSignal h_tsvd n fTrue (m := m)
          hm noise, inner_smul_right]
      _ = 0 := by rw [huu]; ring
  ·
    -- Repackage the predecessor error around the orthogonal remainder.
    calc
      FilterRegularization.estimationError (Rtsvd n (m - 1)) (K n) fTrue noise
          = ePrev := by rfl
      _ = ePrev + 0 := by simp
      _ = r +
            (-(inner ℝ ((S n).rightBasis ((S n).natIndex (h_length n) (m - 1)) : H) fTrue)) •
              ((S n).rightBasis ((S n).natIndex (h_length n) (m - 1)) : H) := by
            simp [r, a, u, j, add_assoc]
  ·
    have hcurr :
        FilterRegularization.estimationError (Rtsvd n m) (K n) fTrue noise =
          ePrev + (a + ξ) • u := by
      -- Apply the single-mode reconstruction update.
      calc
        FilterRegularization.estimationError (Rtsvd n m) (K n) fTrue noise
            = Rtsvd n m ((K n) fTrue + noise) - fTrue := by
                rw [FilterRegularization.estimationError_def]
        _ = Rtsvd n (m - 1) ((K n) fTrue + noise) +
              (((1 / (S n).singularValue j) *
                  inner ℝ v ((K n) fTrue + noise)) • u) - fTrue := by
                rw [tsvdReconstructionStep_apply h_tsvd n (m := m)
                  hm ((K n) fTrue + noise)]
        _ = ePrev + (((1 / (S n).singularValue j) *
              inner ℝ v ((K n) fTrue + noise)) • u) := by
              simp [ePrev, FilterRegularization.estimationError_def, sub_eq_add_neg,
                add_assoc, add_comm]
        _ = ePrev + (a + ξ) • u := by
              rw [inner_add_right, mul_add, add_smul,
                stepMode_signalCoefficient_eq (S := S) (h_length := h_length) n fTrue (m := m)]
              simp [a, ξ, u, v, j, add_smul]
    -- Rewrite the current error using the same remainder.
    calc
      FilterRegularization.estimationError (Rtsvd n m) (K n) fTrue noise
          = ePrev + (a + ξ) • u := hcurr
      _ = r + ξ • u := by
            simp [r, add_assoc, add_smul]

/-- At a positive cutoff, the change in squared TSVD error is the negative
squared signal coefficient plus the squared perturbation coefficient divided
by the squared singular value, all at the newly added mode. -/
theorem backwardErrorStep_pointwise
    {m : ℕ} (hm : 0 < m) (noise : F) :
    ‖FilterRegularization.estimationError (Rtsvd n m) (K n) fTrue noise‖ ^ 2 -
        ‖FilterRegularization.estimationError (Rtsvd n (m - 1)) (K n) fTrue noise‖ ^ 2 =
      -(inner ℝ ((S n).rightBasis ((S n).natIndex (h_length n) (m - 1)) : H) fTrue) ^ 2 +
        ((inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) (m - 1)) : F) noise) ^ 2) /
          ((S n).singularValue ((S n).natIndex (h_length n) (m - 1)) ^ 2) := by
  let j : (S n).Index := (S n).natIndex (h_length n) (m - 1)
  let u : H := ((S n).rightBasis j : H)
  let v : F := ((S n).leftBasis j : F)
  let a : ℝ := inner ℝ u fTrue
  let ξ : ℝ := (1 / (S n).singularValue j) * inner ℝ v noise
  obtain ⟨r, hr_orth, hPrev, hCurr⟩ :=
    backwardErrors_commonRemainder_of_perturbation h_tsvd n fTrue (m := m)
      hm noise
  have hu_norm : ‖u‖ = 1 := by
    simpa [u] using (S n).rightBasis.orthonormal.norm_eq_one j
  have hScalarNorm (t : ℝ) : ‖t • u‖ ^ 2 = t ^ 2 := by
    -- Unit basis vectors turn scalar multiples into scalar squares.
    rw [norm_smul, hu_norm]
    simp [pow_two, Real.norm_eq_abs]
  have hPrevInner : inner ℝ r ((-a) • u) = 0 := by
    rw [inner_smul_right, real_inner_comm, hr_orth]
    simp
  have hCurrInner : inner ℝ r (ξ • u) = 0 := by
    rw [inner_smul_right, real_inner_comm, hr_orth]
    simp
  have hPrevNorm :
      ‖r + (-a) • u‖ ^ 2 = ‖r‖ ^ 2 + a ^ 2 := by
    calc
      ‖r + (-a) • u‖ ^ 2 = ‖r‖ ^ 2 + ‖(-a) • u‖ ^ 2 := by
        simpa [pow_two] using
          norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero r ((-a) • u) hPrevInner
      _ = ‖r‖ ^ 2 + (-a) ^ 2 := by rw [hScalarNorm (-a)]
      _ = ‖r‖ ^ 2 + a ^ 2 := by ring
  have hCurrNorm :
      ‖r + ξ • u‖ ^ 2 = ‖r‖ ^ 2 + ξ ^ 2 := by
    calc
      ‖r + ξ • u‖ ^ 2 = ‖r‖ ^ 2 + ‖ξ • u‖ ^ 2 := by
        simpa [pow_two] using
          norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero r (ξ • u) hCurrInner
      _ = ‖r‖ ^ 2 + ξ ^ 2 := by rw [hScalarNorm ξ]
  have hs_ne : (S n).singularValue j ≠ 0 := ne_of_gt ((S n).singularValue_pos j)
  calc
    ‖FilterRegularization.estimationError (Rtsvd n m) (K n) fTrue noise‖ ^ 2 -
        ‖FilterRegularization.estimationError (Rtsvd n (m - 1)) (K n) fTrue noise‖ ^ 2
        = (‖r‖ ^ 2 + ξ ^ 2) - (‖r‖ ^ 2 + a ^ 2) := by rw [hCurr, hPrev, hCurrNorm, hPrevNorm]
    _ = -(a ^ 2) + ξ ^ 2 := by ring
    _ = -(a ^ 2) +
          (((1 / (S n).singularValue j) * inner ℝ v noise) ^ 2) := by
          simp [ξ]
    _ = -(a ^ 2) +
          ((inner ℝ v noise) ^ 2) / ((S n).singularValue j ^ 2) := by
          field_simp [hs_ne]
    _ = -(inner ℝ ((S n).rightBasis ((S n).natIndex (h_length n) (m - 1)) : H) fTrue) ^ 2 +
          ((inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) (m - 1)) : F) noise) ^ 2) /
            ((S n).singularValue ((S n).natIndex (h_length n) (m - 1)) ^ 2) := by
          simp [a, u, v, j]

open MeasureTheory

section

variable {Ω : Type u} [MeasurableSpace Ω]
variable (μ : Measure Ω) [hμ : IsProbabilityMeasure μ] (η : ℕ → Ω → F)

include hμ

/-- For square-integrable noise at `n` under a probability measure, the
backward TSVD risk increment at a positive cutoff subtracts the squared
right-mode signal coefficient and adds the left-mode noise second moment
divided by the squared singular value. -/
theorem expectedSqErrorObjective_backwardStep_eq_modeSecondMoment
    {m : ℕ} (hm : 0 < m) (h_noise_memLp : MeasureTheory.MemLp (η n) 2 μ) :
    expectedSqErrorObjective μ K Rtsvd fTrue η n m -
        expectedSqErrorObjective μ K Rtsvd fTrue η n (m - 1) =
      -(inner ℝ ((S n).rightBasis ((S n).natIndex (h_length n) (m - 1)) : H) fTrue) ^ 2 +
        (∫ ω, (inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) (m - 1)) : F)
          (η n ω)) ^ 2 ∂μ) / (S n).singularValue ((S n).natIndex (h_length n) (m - 1)) ^ 2 := by
  let j : (S n).Index := (S n).natIndex (h_length n) (m - 1)
  let u : H := ((S n).rightBasis j : H)
  let v : F := ((S n).leftBasis j : F)
  let a : ℝ := inner ℝ u fTrue
  let s : ℝ := (S n).singularValue j
  have hErrorMemLp (k : ℕ) :
      MeasureTheory.MemLp
        (fun ω ↦ FilterRegularization.estimationError (Rtsvd n k) (K n) fTrue (η n ω)) 2 μ := by
    have hNoiseImage :
        MeasureTheory.MemLp (fun ω ↦ Rtsvd n k (η n ω)) 2 μ := by
      -- The reconstruction applied to the noise is still an `L²` random field.
      simpa using h_noise_memLp.continuousLinearMap_comp (Rtsvd n k)
    have hConst :
        MeasureTheory.MemLp (fun _ : Ω ↦ Rtsvd n k ((K n) fTrue) - fTrue) 2 μ := by
      simpa using
        (MeasureTheory.memLp_const
          (α := Ω) (μ := μ) (p := (2 : ENNReal))
          (c := Rtsvd n k ((K n) fTrue) - fTrue))
    -- Rewrite the estimation error as a fixed bias plus the linear noise image.
    convert hConst.add hNoiseImage using 1
    funext ω
    simp [FilterRegularization.estimationError_def, sub_eq_add_neg,
      add_left_comm, add_comm, map_add]
  have hCurrInt :
      MeasureTheory.Integrable
        (fun ω ↦ ‖FilterRegularization.estimationError (Rtsvd n m) (K n) fTrue (η n ω)‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (hErrorMemLp m).aestronglyMeasurable).mp (hErrorMemLp m)
  have hPrevInt :
      MeasureTheory.Integrable
        (fun ω ↦ ‖FilterRegularization.estimationError (Rtsvd n (m - 1)) (K n) fTrue (η n ω)‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (hErrorMemLp (m - 1)).aestronglyMeasurable).mp
      (hErrorMemLp (m - 1))
  have hConstInt : MeasureTheory.Integrable (fun _ : Ω ↦ (-(a ^ 2) : ℝ)) μ :=
    MeasureTheory.integrable_const _
  have hNoiseModeLp : MeasureTheory.MemLp (fun ω ↦ inner ℝ v (η n ω)) 2 μ := by
    simpa [v] using MeasureTheory.MemLp.const_inner v h_noise_memLp
  have hNoiseModeSqInt :
      MeasureTheory.Integrable (fun ω ↦ (inner ℝ v (η n ω)) ^ 2) μ :=
    MeasureTheory.MemLp.integrable_sq hNoiseModeLp
  have hVarInt : MeasureTheory.Integrable
      (fun ω ↦ (inner ℝ v (η n ω)) ^ 2 / s ^ 2) μ :=
    hNoiseModeSqInt.div_const (s ^ 2)
  have hPointwise :
      (fun ω ↦
        ‖FilterRegularization.estimationError (Rtsvd n m) (K n) fTrue (η n ω)‖ ^ 2 -
          ‖FilterRegularization.estimationError (Rtsvd n (m - 1)) (K n) fTrue (η n ω)‖ ^ 2) =
        fun ω ↦ -(a ^ 2) + ((inner ℝ v (η n ω)) ^ 2) / (s ^ 2) := by
    funext ω
    exact backwardErrorStep_pointwise h_tsvd n fTrue hm (η n ω)
  rw [expectedSqErrorObjective_apply, expectedSqErrorObjective_apply,
    FilterRegularization.expectedSqEstimationError_def,
    FilterRegularization.expectedSqEstimationError_def,
    ← MeasureTheory.integral_sub hCurrInt hPrevInt, hPointwise,
    MeasureTheory.integral_add hConstInt hVarInt, MeasureTheory.integral_div]
  simp [MeasureTheory.integral_const, a, u, v, s, j]

/-- Under the exact algebraic square-decay laws and the second-moment
formula for the added mode, the backward TSVD risk increment is the sum
of the negative power-law signal term and the power-law variance term. -/
theorem expectedSqErrorObjective_backwardStep_eq_of_modeVariance
    (b c p q σ : ℝ) {m : ℕ} (hm : 0 < m)
    (h_noise_memLp : MemLp (η n) 2 μ)
    (h_noise_modeVariance :
      ∫ ω, (inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) (m - 1)) : F) (η n ω)) ^ 2 ∂μ =
        σ ^ 2 / (n : ℝ))
    (h_singularDecay : (S n).HasAlgebraicSingularValueSquareDecay (h_length n) c p)
    (h_fourierDecay : (S n).HasAlgebraicFourierCoefficientSquareDecay (h_length n) fTrue b q) :
    expectedSqErrorObjective μ K Rtsvd fTrue η n m -
        expectedSqErrorObjective μ K Rtsvd fTrue η n (m - 1) =
      -b * (m : ℝ) ^ (-q) + ((σ ^ 2) / (n : ℝ)) * (1 / c) * (m : ℝ) ^ p := by
  have ha := ((S n).hasAlgebraicFourierCoefficientSquareDecay_iff
    (h_length n) fTrue b q).mp h_fourierDecay ⟨m, hm⟩
  have hs := ((S n).hasAlgebraicSingularValueSquareDecay_iff
    (h_length n) c p).mp h_singularDecay ⟨m, hm⟩
  change (inner ℝ ((S n).rightBasis ((S n).natIndex (h_length n) (m - 1)) : H) fTrue) ^ 2 =
    b * (m : ℝ) ^ (-q) at ha
  change (S n).singularValue ((S n).natIndex (h_length n) (m - 1)) ^ 2 =
    c * (m : ℝ) ^ (-p) at hs
  have hm_real : 0 < (m : ℝ) := by exact_mod_cast hm
  rw [expectedSqErrorObjective_backwardStep_eq_modeSecondMoment h_tsvd n fTrue μ η hm
    h_noise_memLp, ha, h_noise_modeVariance, hs, Real.rpow_neg hm_real.le p,
    ← div_eq_mul_inv, div_div_eq_mul_div]
  ring

/-- Under the exact algebraic square-decay and mode second-moment laws,
the forward TSVD risk increment uses the power-law terms at the successor cutoff. -/
theorem expectedSqErrorObjective_forwardStep_eq
    (b c p q σ : ℝ) (m : ℕ)
    (h_noise_memLp : MemLp (η n) 2 μ)
    (h_noise_modeVariance :
      ∫ ω, (inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) m) : F) (η n ω)) ^ 2 ∂μ =
        σ ^ 2 / (n : ℝ))
    (h_singularDecay : (S n).HasAlgebraicSingularValueSquareDecay (h_length n) c p)
    (h_fourierDecay : (S n).HasAlgebraicFourierCoefficientSquareDecay (h_length n) fTrue b q) :
    fwdDiff 1 (expectedSqErrorObjective μ K Rtsvd fTrue η n) m =
      -b * ((m + 1 : ℕ) : ℝ) ^ (-q) +
        ((σ ^ 2) / (n : ℝ)) * (1 / c) * ((m + 1 : ℕ) : ℝ) ^ p := by
  rw [fwdDiff]
  simpa only [Nat.succ_sub_one] using
    expectedSqErrorObjective_backwardStep_eq_of_modeVariance h_tsvd n fTrue μ η b c p q σ
      (Nat.succ_pos m) h_noise_memLp (by simpa using h_noise_modeVariance)
      h_singularDecay h_fourierDecay

end

end TsvdEstimation

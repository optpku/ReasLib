/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InverseProblems.TSVD.Objective
public import ReasLib.Analysis.InverseProblems.TSVD.Reconstruction
public import ReasLib.Analysis.InverseProblems.TSVD.Benchmark
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Expected residuals of TSVD reconstructions

The residual decrement at one cutoff telescopes to finite noise and signal
windows, including at the full cutoff.
-/

public section

open scoped Asymptotics TsvdEstimation.Notation
open TsvdEstimation

namespace TsvdGcv

universe u v w

section

variable {Ω : Type u} [MeasurableSpace Ω]
variable {H : Type v} {F : Type w}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Integrating the pointwise backward residual-step
identity gives the exact one-mode decrement in the expected GCV numerator. -/
lemma expectedResidualObjective_backwardStep_eq
    (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ]
    (K : ℕ → H →L[ℝ] F)
    (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
    (h_length : ∀ n, (S n).length = ⊤)
    (fTrue : H)
    (b c p q σ : ℝ)
    (η : ℕ → Ω → F)
    (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
    (n m : ℕ)
    (h_b : 0 < b)
    (h_c : 0 < c)
    (h_p : 1 < p)
    (h_q : 1 < q)
    (h_σ : 0 < σ)
    (h_noise_memLp : ∀ n, MeasureTheory.MemLp (η n) 2 μ)
    (h_noise_meanZero : ∀ n, ∫ ω, η n ω ∂μ = 0)
    (h_noise_modeVariance :
      ∀ n i,
        ∫ ω,
          (inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) i) : F) (η n ω)) ^ 2 ∂μ =
            σ ^ 2 / (n : ℝ))
    (h_singularDecay :
      ∀ n, (S n).HasAlgebraicSingularValueSquareDecay (h_length n) c p)
    (h_fourierDecay :
      ∀ n, (S n).HasAlgebraicFourierCoefficientSquareDecay (h_length n) fTrue b q)
    (h_tsvd : IsTsvdReconstructionFamily K S h_length Rtsvd)
    (hm : 0 < m) :
    expectedResidualObjective μ K Rtsvd fTrue η n m -
        expectedResidualObjective μ K Rtsvd fTrue η n (m - 1) =
      -(b * c * (m : ℝ) ^ (-(p + q)) / (n : ℝ) + (σ ^ 2) / (n : ℝ) ^ 2) := by
  let j : (S n).Index := (S n).natIndex (h_length n) (m - 1)
  let u : H := ((S n).rightBasis j : H)
  let v : F := ((S n).leftBasis j : F)
  let s : ℝ := (S n).singularValue j
  let a : ℝ := inner ℝ v ((K n) fTrue)
  have h_two_le : (1 : ENNReal) ≤ (2 : ENNReal) := by
    norm_num
  have hResidualMemLp (k : ℕ) :
      MeasureTheory.MemLp
        (fun ω ↦ K n (Rtsvd n k (K n fTrue + η n ω)) - (K n fTrue + η n ω))
        2 μ := by
    let A : F →L[ℝ] F := (K n).comp (Rtsvd n k) - ContinuousLinearMap.id ℝ F
    have hNoiseImage : MeasureTheory.MemLp (fun ω ↦ A (η n ω)) 2 μ := by
      simpa [A] using (h_noise_memLp n).continuousLinearMap_comp A
    have hConst :
        MeasureTheory.MemLp
          (fun _ : Ω ↦ K n (Rtsvd n k (K n fTrue)) - K n fTrue)
          2 μ := by
      simpa using
        (MeasureTheory.memLp_const
          (α := Ω) (μ := μ) (p := (2 : ENNReal))
          (c := K n (Rtsvd n k (K n fTrue)) - K n fTrue))
    -- Split the residual into a fixed bias term and the linear image of the
    -- noise through `(K n) ∘ Rtsvd n k - 1`.
    convert hConst.add hNoiseImage using 1
    funext ω
    simp [A, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, map_add]
  have hCurrInt :
      MeasureTheory.Integrable
        (fun ω ↦ ‖K n (Rtsvd n m (K n fTrue + η n ω)) - (K n fTrue + η n ω)‖ ^ 2 / (n : ℝ)) μ := by
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
      (MeasureTheory.MemLp.integrable_norm_pow (p := 2) (hResidualMemLp m) (by decide)).const_mul
        ((n : ℝ)⁻¹)
  have hPrevInt :
      MeasureTheory.Integrable
        (fun ω ↦
          ‖K n (Rtsvd n (m - 1) (K n fTrue + η n ω)) - (K n fTrue + η n ω)‖ ^ 2 / (n : ℝ)) μ := by
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
      (MeasureTheory.MemLp.integrable_norm_pow (p := 2) (hResidualMemLp (m - 1)) (by decide)).const_mul
        ((n : ℝ)⁻¹)
  have hNoiseModeLp : MeasureTheory.MemLp (fun ω ↦ inner ℝ v (η n ω)) 2 μ := by
    simpa [v] using MeasureTheory.MemLp.const_inner v (h_noise_memLp n)
  have hNoiseModeInt :
      MeasureTheory.Integrable (fun ω ↦ inner ℝ v (η n ω)) μ :=
    hNoiseModeLp.integrable h_two_le
  have hNoiseModeSqInt :
      MeasureTheory.Integrable (fun ω ↦ (inner ℝ v (η n ω)) ^ 2) μ :=
    MeasureTheory.MemLp.integrable_sq hNoiseModeLp
  have hCoeffSquareInt :
      MeasureTheory.Integrable
        (fun ω ↦ (inner ℝ v (K n fTrue + η n ω)) ^ 2) μ := by
    have hConst : MeasureTheory.MemLp (fun _ : Ω ↦ a) 2 μ := by
      simpa using
        (MeasureTheory.memLp_const (α := Ω) (μ := μ) (p := (2 : ENNReal)) (c := a))
    have hCoeffLp :
        MeasureTheory.MemLp
          (fun ω ↦ a + inner ℝ v (η n ω))
          2 μ :=
      hConst.add hNoiseModeLp
    -- Normalize the coefficient through its constant-plus-noise spelling before
    -- applying the standard `L²` square-integrability rule.
    simpa [a, inner_add_right] using (MeasureTheory.MemLp.integrable_sq hCoeffLp)
  have hCoeffPointwise :
      (fun ω ↦
        ‖K n (Rtsvd n m (K n fTrue + η n ω)) - (K n fTrue + η n ω)‖ ^ 2 / (n : ℝ) -
          ‖K n (Rtsvd n (m - 1) (K n fTrue + η n ω)) - (K n fTrue + η n ω)‖ ^ 2 / (n : ℝ)) =
        fun ω ↦ (-(n : ℝ)⁻¹) * (inner ℝ v (K n fTrue + η n ω)) ^ 2 := by
    funext ω
    calc
      ‖K n (Rtsvd n m (K n fTrue + η n ω)) - (K n fTrue + η n ω)‖ ^ 2 / (n : ℝ) -
          ‖K n (Rtsvd n (m - 1) (K n fTrue + η n ω)) - (K n fTrue + η n ω)‖ ^ 2 / (n : ℝ)
          =
            (‖K n (Rtsvd n m (K n fTrue + η n ω)) - (K n fTrue + η n ω)‖ ^ 2 -
              ‖K n (Rtsvd n (m - 1) (K n fTrue + η n ω)) - (K n fTrue + η n ω)‖ ^ 2) / (n : ℝ) := by
                ring
      _ = (-(inner ℝ v (K n fTrue + η n ω)) ^ 2) / (n : ℝ) := by
            rw [backwardResidualStep_pointwise
              K S h_length Rtsvd h_tsvd n hm (K n fTrue + η n ω)]
      _ = (-(n : ℝ)⁻¹) * (inner ℝ v (K n fTrue + η n ω)) ^ 2 := by
            ring
  have hNoiseCoeffZero :
      ∫ ω, inner ℝ v (η n ω) ∂μ = 0 := by
    have hEtaInt : MeasureTheory.Integrable (η n) μ :=
      (h_noise_memLp n).integrable h_two_le
    -- Push the fixed inner-product pairing through the integral and use the
    -- mean-zero white-noise hypothesis.
    rw [integral_inner hEtaInt v, h_noise_meanZero n]
    simp
  have hCoeffDecomp :
      (fun ω ↦ (inner ℝ v (K n fTrue + η n ω)) ^ 2) =
        fun ω ↦ a ^ 2 + (2 * a) * inner ℝ v (η n ω) + (inner ℝ v (η n ω)) ^ 2 := by
    funext ω
    rw [inner_add_right]
    ring
  have hCoeffIntegral :
      ∫ ω, (inner ℝ v (K n fTrue + η n ω)) ^ 2 ∂μ =
        a ^ 2 + σ ^ 2 / (n : ℝ) := by
    have hConstInt : MeasureTheory.Integrable (fun _ : Ω ↦ a ^ 2) μ :=
      MeasureTheory.integrable_const _
    have hCrossInt :
        MeasureTheory.Integrable (fun ω ↦ (2 * a) * inner ℝ v (η n ω)) μ := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hNoiseModeInt.const_mul (2 * a)
    have hAssoc :
        (fun ω ↦ a ^ 2 + (2 * a) * inner ℝ v (η n ω) + (inner ℝ v (η n ω)) ^ 2) =
          fun ω ↦ a ^ 2 + ((2 * a) * inner ℝ v (η n ω) + (inner ℝ v (η n ω)) ^ 2) := by
      funext ω
      ring
    have hSplit :
        ∫ ω, a ^ 2 + ((2 * a) * inner ℝ v (η n ω) + (inner ℝ v (η n ω)) ^ 2) ∂μ =
          ∫ _ : Ω, a ^ 2 ∂μ + ∫ ω, (2 * a) * inner ℝ v (η n ω) + (inner ℝ v (η n ω)) ^ 2 ∂μ := by
      simpa using
        (MeasureTheory.integral_add
          (μ := μ)
          (f := fun _ : Ω ↦ a ^ 2)
          (g := fun ω ↦ (2 * a) * inner ℝ v (η n ω) + (inner ℝ v (η n ω)) ^ 2)
          hConstInt (hCrossInt.add hNoiseModeSqInt))
    have hCrossVarianceSplit :
        ∫ ω, (2 * a) * inner ℝ v (η n ω) + (inner ℝ v (η n ω)) ^ 2 ∂μ =
          ∫ ω, (2 * a) * inner ℝ v (η n ω) ∂μ +
            ∫ ω, (inner ℝ v (η n ω)) ^ 2 ∂μ := by
      simpa using
        (MeasureTheory.integral_add
          (μ := μ)
          (f := fun ω ↦ (2 * a) * inner ℝ v (η n ω))
          (g := fun ω ↦ (inner ℝ v (η n ω)) ^ 2)
          hCrossInt hNoiseModeSqInt)
    have hConstEval : ∫ _ : Ω, a ^ 2 ∂μ = a ^ 2 := by
      simp [MeasureTheory.integral_const]
    rw [hCoeffDecomp]
    rw [hAssoc]
    rw [hSplit, hCrossVarianceSplit, hConstEval]
    have hCrossZero :
        ∫ ω, (2 * a) * inner ℝ v (η n ω) ∂μ = 0 := by
      -- The cross term is a fixed scalar multiple of the mean-zero noise mode.
      rw [MeasureTheory.integral_const_mul, hNoiseCoeffZero]
      simp
    rw [hCrossZero, zero_add, h_noise_modeVariance n (m - 1)]
  have hcoeff :
      a = s * inner ℝ u fTrue := by
    -- Move `K n` across the inner product and use the singular-system
    -- eigenrelation on the chosen mode.
    dsimp [a, s, u, v]
    rw [← ContinuousLinearMap.adjoint_inner_left (K n) fTrue ((S n).leftBasis j : F),
      (S n).adjoint_map_left j, real_inner_smul_left]
    simp
  have haSq :
      a ^ 2 = b * c * (m : ℝ) ^ (-(p + q)) := by
    have hFourier :
        (inner ℝ u fTrue) ^ 2 = b * (m : ℝ) ^ (-q) := by
      have h := h_fourierDecay n ⟨m, hm⟩
      have hseq := (S n).generalizedFourierCoefficientSequence_apply (h_length n) fTrue ⟨m, hm⟩
      rw [hseq] at h
      simpa only [u, j, PNat.natPred_eq_pred, Nat.pred_eq_sub_one, PNat.mk_coe] using h
    have hSingular :
        s ^ 2 = c * (m : ℝ) ^ (-p) := by
      have h := h_singularDecay n ⟨m, hm⟩
      have hseq := (S n).singularValueSequence_apply (h_length n) ⟨m, hm⟩
      rw [hseq] at h
      simpa only [s, j, PNat.natPred_eq_pred, Nat.pred_eq_sub_one, PNat.mk_coe] using h
    have hm_real_pos : 0 < (m : ℝ) := by
      exact_mod_cast hm
    calc
      a ^ 2 = s ^ 2 * (inner ℝ u fTrue) ^ 2 := by rw [hcoeff]; ring
      _ = (c * (m : ℝ) ^ (-p)) * (b * (m : ℝ) ^ (-q)) := by rw [hSingular, hFourier]
      _ = b * c * ((m : ℝ) ^ (-p) * (m : ℝ) ^ (-q)) := by ring
      _ = b * c * (m : ℝ) ^ (-(p + q)) := by
            rw [← Real.rpow_add hm_real_pos]
            congr 2
            ring
  -- Integrate the normalized pointwise residual step,
  -- then substitute the scalar signal and variance profiles exactly once.
  simp only [expectedResidualObjective_apply]
  rw [← MeasureTheory.integral_sub hCurrInt hPrevInt]
  rw [hCoeffPointwise, MeasureTheory.integral_const_mul, hCoeffIntegral]
  calc
    (-(n : ℝ)⁻¹) * (a ^ 2 + σ ^ 2 / (n : ℝ))
        = -(a ^ 2 / (n : ℝ) + (σ ^ 2) / (n : ℝ) ^ 2) := by
            ring_nf
    _ = -(b * c * (m : ℝ) ^ (-(p + q)) / (n : ℝ) + (σ ^ 2) / (n : ℝ) ^ 2) := by
          rw [haSq]

/-- Telescoping the exact backward residual-step
identity from `m + 1` through `k` rewrites the residual numerator at `m` into
the residual at `k` plus the accumulated one-step decrements. -/
lemma expectedResidualObjective_telescope_eq
    (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ]
    (K : ℕ → H →L[ℝ] F)
    (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
    (h_length : ∀ n, (S n).length = ⊤)
    (fTrue : H)
    (b c p q σ : ℝ)
    (η : ℕ → Ω → F)
    (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
    (n m k : ℕ)
    (h_b : 0 < b)
    (h_c : 0 < c)
    (h_p : 1 < p)
    (h_q : 1 < q)
    (h_σ : 0 < σ)
    (h_noise_memLp : ∀ n, MeasureTheory.MemLp (η n) 2 μ)
    (h_noise_meanZero : ∀ n, ∫ ω, η n ω ∂μ = 0)
    (h_noise_modeVariance :
      ∀ n i,
        ∫ ω,
          (inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) i) : F) (η n ω)) ^ 2 ∂μ =
            σ ^ 2 / (n : ℝ))
    (h_singularDecay :
      ∀ n, (S n).HasAlgebraicSingularValueSquareDecay (h_length n) c p)
    (h_fourierDecay :
      ∀ n, (S n).HasAlgebraicFourierCoefficientSquareDecay (h_length n) fTrue b q)
    (h_tsvd : IsTsvdReconstructionFamily K S h_length Rtsvd)
    (hmk : m ≤ k)
    (hk_le_n : k ≤ n) :
    expectedResidualObjective μ K Rtsvd fTrue η n m =
      expectedResidualObjective μ K Rtsvd fTrue η n k +
        Finset.sum (Finset.Icc (m + 1) k) (fun j ↦
          b * c * (j : ℝ) ^ (-(p + q)) / (n : ℝ) + (σ ^ 2) / (n : ℝ) ^ 2) := by
  let stepTerm : ℕ → ℝ := fun j ↦
    b * c * (j : ℝ) ^ (-(p + q)) / (n : ℝ) + (σ ^ 2) / (n : ℝ) ^ 2
  have hAux :
      ∀ d : ℕ,
        m + d ≤ n →
          expectedResidualObjective μ K Rtsvd fTrue η n m =
            expectedResidualObjective μ K Rtsvd fTrue η n (m + d) +
              Finset.sum (Finset.Icc (m + 1) (m + d)) stepTerm := by
    intro d
    induction d with
    | zero =>
        intro _
        -- At zero gap the interval sum is empty, so the telescope is exact.
        simp [stepTerm]
    | succ d ih =>
        intro hmds_le_n
        have hmd_le_n : m + d ≤ n :=
          Nat.le_trans (Nat.le_succ _) hmds_le_n
        have hstep :
            expectedResidualObjective μ K Rtsvd fTrue η n (m + d) =
              expectedResidualObjective μ K Rtsvd fTrue η n (m + Nat.succ d) +
                stepTerm (m + Nat.succ d) := by
          -- Rewrite the successor residual through the exact backward
          -- decrement at the index `m + d + 1`.
          have hback :=
            expectedResidualObjective_backwardStep_eq
              (μ := μ) (K := K) (S := S) (h_length := h_length) (fTrue := fTrue)
              (b := b) (c := c) (p := p) (q := q) (σ := σ) (η := η)
              (Rtsvd := Rtsvd) (n := n) (m := m + Nat.succ d)
              (h_b := h_b) (h_c := h_c) (h_p := h_p) (h_q := h_q) (h_σ := h_σ)
              (h_noise_memLp := h_noise_memLp) (h_noise_meanZero := h_noise_meanZero)
              (h_noise_modeVariance := h_noise_modeVariance)
              (h_singularDecay := h_singularDecay) (h_fourierDecay := h_fourierDecay)
              (h_tsvd := h_tsvd) (hm := Nat.succ_pos _)
          dsimp [stepTerm] at hback
          linarith
        have hsum :
            Finset.sum (Finset.Icc (m + 1) (m + Nat.succ d)) stepTerm =
              Finset.sum (Finset.Icc (m + 1) (m + d)) stepTerm +
                stepTerm (m + Nat.succ d) := by
          -- Split the interval at its top endpoint so the new step term matches
          -- the exact residual-step identity.
          have hIcc :
              Finset.Icc (m + 1) (m + Nat.succ d) =
                insert (m + Nat.succ d) (Finset.Icc (m + 1) (m + d)) := by
            ext x
            simp
            omega
          rw [hIcc, Finset.sum_insert]
          · ring
          · simp
        calc
          expectedResidualObjective μ K Rtsvd fTrue η n m
              =
            expectedResidualObjective μ K Rtsvd fTrue η n (m + d) +
              Finset.sum (Finset.Icc (m + 1) (m + d)) stepTerm := ih hmd_le_n
          _ =
            (expectedResidualObjective μ K Rtsvd fTrue η n (m + Nat.succ d) +
                stepTerm (m + Nat.succ d)) +
              Finset.sum (Finset.Icc (m + 1) (m + d)) stepTerm := by
                rw [hstep]
          _ =
            expectedResidualObjective μ K Rtsvd fTrue η n (m + Nat.succ d) +
              Finset.sum (Finset.Icc (m + 1) (m + Nat.succ d)) stepTerm := by
                rw [hsum]
                ring
  -- Reindex the auxiliary telescope by the concrete gap `k - m`.
  simpa [stepTerm, Nat.add_sub_of_le hmk] using
    hAux (k - m) (by simpa [Nat.add_sub_of_le hmk] using hk_le_n)

/-- Telescoping the exact backward residual-step
identity from `m + 1` through `k` bounds the residual numerator at `m` below by
the residual at `k` plus the accumulated one-step decrements. -/
lemma expectedResidualObjective_telescope_lowerBound
    (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ]
    (K : ℕ → H →L[ℝ] F)
    (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
    (h_length : ∀ n, (S n).length = ⊤)
    (fTrue : H)
    (b c p q σ : ℝ)
    (η : ℕ → Ω → F)
    (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
    (n m k : ℕ)
    (h_b : 0 < b)
    (h_c : 0 < c)
    (h_p : 1 < p)
    (h_q : 1 < q)
    (h_σ : 0 < σ)
    (h_noise_memLp : ∀ n, MeasureTheory.MemLp (η n) 2 μ)
    (h_noise_meanZero : ∀ n, ∫ ω, η n ω ∂μ = 0)
    (h_noise_modeVariance :
      ∀ n i,
        ∫ ω,
          (inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) i) : F) (η n ω)) ^ 2 ∂μ =
            σ ^ 2 / (n : ℝ))
    (h_singularDecay :
      ∀ n, (S n).HasAlgebraicSingularValueSquareDecay (h_length n) c p)
    (h_fourierDecay :
      ∀ n, (S n).HasAlgebraicFourierCoefficientSquareDecay (h_length n) fTrue b q)
    (h_tsvd : IsTsvdReconstructionFamily K S h_length Rtsvd)
    (hmk : m ≤ k)
    (hk_le_n : k ≤ n) :
    expectedResidualObjective μ K Rtsvd fTrue η n k +
        Finset.sum (Finset.Icc (m + 1) k) (fun j ↦
          b * c * (j : ℝ) ^ (-(p + q)) / (n : ℝ) + (σ ^ 2) / (n : ℝ) ^ 2) ≤
      expectedResidualObjective μ K Rtsvd fTrue η n m := by
  let stepTerm : ℕ → ℝ := fun j ↦
    b * c * (j : ℝ) ^ (-(p + q)) / (n : ℝ) + (σ ^ 2) / (n : ℝ) ^ 2
  have hAux :
      ∀ d : ℕ,
        m + d ≤ n →
          expectedResidualObjective μ K Rtsvd fTrue η n (m + d) +
              Finset.sum (Finset.Icc (m + 1) (m + d)) stepTerm ≤
            expectedResidualObjective μ K Rtsvd fTrue η n m := by
    intro d
    induction d with
    | zero =>
        intro _
        -- At zero gap the interval sum is empty, so the telescope is exact.
        simp [stepTerm]
    | succ d ih =>
        intro hmds_le_n
        have hmd_le_n : m + d ≤ n :=
          Nat.le_trans (Nat.le_succ _) hmds_le_n
        have hstep :
            expectedResidualObjective μ K Rtsvd fTrue η n (m + Nat.succ d) +
                stepTerm (m + Nat.succ d) =
              expectedResidualObjective μ K Rtsvd fTrue η n (m + d) := by
          -- Rewrite the successor residual through the exact backward
          -- decrement at the index `m + d + 1`.
          have hback :=
            expectedResidualObjective_backwardStep_eq
              (μ := μ) (K := K) (S := S) (h_length := h_length) (fTrue := fTrue)
              (b := b) (c := c) (p := p) (q := q) (σ := σ) (η := η)
              (Rtsvd := Rtsvd) (n := n) (m := m + Nat.succ d)
              (h_b := h_b) (h_c := h_c) (h_p := h_p) (h_q := h_q) (h_σ := h_σ)
              (h_noise_memLp := h_noise_memLp) (h_noise_meanZero := h_noise_meanZero)
              (h_noise_modeVariance := h_noise_modeVariance)
              (h_singularDecay := h_singularDecay) (h_fourierDecay := h_fourierDecay)
              (h_tsvd := h_tsvd) (hm := Nat.succ_pos _)
          dsimp [stepTerm] at hback
          have hpred : m + Nat.succ d - 1 = m + d := by
            omega
          linarith
        have hsum :
            Finset.sum (Finset.Icc (m + 1) (m + Nat.succ d)) stepTerm =
              Finset.sum (Finset.Icc (m + 1) (m + d)) stepTerm +
                stepTerm (m + Nat.succ d) := by
          -- Split the finite interval at its top endpoint so the new step term
          -- matches the successor residual identity.
          have hIcc :
              Finset.Icc (m + 1) (m + Nat.succ d) =
                insert (m + Nat.succ d) (Finset.Icc (m + 1) (m + d)) := by
            ext x
            simp
            omega
          rw [hIcc, Finset.sum_insert]
          · ring
          · simp
        calc
          expectedResidualObjective μ K Rtsvd fTrue η n (m + Nat.succ d) +
              Finset.sum (Finset.Icc (m + 1) (m + Nat.succ d)) stepTerm
              =
            (expectedResidualObjective μ K Rtsvd fTrue η n (m + Nat.succ d) +
                stepTerm (m + Nat.succ d)) +
              Finset.sum (Finset.Icc (m + 1) (m + d)) stepTerm := by
                rw [hsum]
                ring
          _ =
            expectedResidualObjective μ K Rtsvd fTrue η n (m + d) +
              Finset.sum (Finset.Icc (m + 1) (m + d)) stepTerm := by
                rw [hstep]
          _ ≤ expectedResidualObjective μ K Rtsvd fTrue η n m := ih hmd_le_n
  -- Reindex the auxiliary telescope by the concrete gap `k - m`.
  simpa [stepTerm, Nat.add_sub_of_le hmk] using
    hAux (k - m) (by simpa [Nat.add_sub_of_le hmk] using hk_le_n)

/-- Every omitted TSVD mode contributes at least one
noise-window variance term to the expected residual numerator. -/
lemma expectedResidualObjective_noiseWindow_lowerBound
    (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ]
    (K : ℕ → H →L[ℝ] F)
    (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
    (h_length : ∀ n, (S n).length = ⊤)
    (fTrue : H)
    (b c p q σ : ℝ)
    (η : ℕ → Ω → F)
    (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
    (n m : ℕ)
    (h_b : 0 < b)
    (h_c : 0 < c)
    (h_p : 1 < p)
    (h_q : 1 < q)
    (h_σ : 0 < σ)
    (h_noise_memLp : ∀ n, MeasureTheory.MemLp (η n) 2 μ)
    (h_noise_meanZero : ∀ n, ∫ ω, η n ω ∂μ = 0)
    (h_noise_modeVariance :
      ∀ n i,
        ∫ ω,
          (inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) i) : F) (η n ω)) ^ 2 ∂μ =
            σ ^ 2 / (n : ℝ))
    (h_singularDecay :
      ∀ n, (S n).HasAlgebraicSingularValueSquareDecay (h_length n) c p)
    (h_fourierDecay :
      ∀ n, (S n).HasAlgebraicFourierCoefficientSquareDecay (h_length n) fTrue b q)
    (h_tsvd : IsTsvdReconstructionFamily K S h_length Rtsvd)
    (hm_lt : m < n) :
    (((n - m : ℕ) : ℝ) * (σ ^ 2)) / (n : ℝ) ^ 2 ≤
      expectedResidualObjective μ K Rtsvd fTrue η n m := by
  have hAux :
      ∀ t : ℕ,
        t ≤ n →
          ((t : ℝ) * (σ ^ 2)) / (n : ℝ) ^ 2 ≤
            expectedResidualObjective μ K Rtsvd fTrue η n (n - t) := by
    intro t
    induction t with
    | zero =>
        intro _
        simpa using expectedResidualObjective_nonneg μ K Rtsvd fTrue η n n
    | succ t iht =>
        intro ht
        have ht_le : t ≤ n := Nat.le_of_succ_le ht
        have ht_lt_n : t < n := lt_of_lt_of_le (Nat.lt_succ_self t) ht
        have hstep :
            expectedResidualObjective μ K Rtsvd fTrue η n (n - t) -
                expectedResidualObjective μ K Rtsvd fTrue η n (n - t - 1) =
              -(b * c * ((n - t : ℕ) : ℝ) ^ (-(p + q)) / (n : ℝ) +
                (σ ^ 2) / (n : ℝ) ^ 2) :=
          expectedResidualObjective_backwardStep_eq
            (μ := μ) (K := K) (S := S) (h_length := h_length) (fTrue := fTrue)
            (b := b) (c := c) (p := p) (q := q) (σ := σ) (η := η)
            (Rtsvd := Rtsvd) (n := n) (m := n - t)
            (h_b := h_b) (h_c := h_c) (h_p := h_p) (h_q := h_q) (h_σ := h_σ)
            (h_noise_memLp := h_noise_memLp) (h_noise_meanZero := h_noise_meanZero)
            (h_noise_modeVariance := h_noise_modeVariance)
            (h_singularDecay := h_singularDecay) (h_fourierDecay := h_fourierDecay)
            (h_tsvd := h_tsvd) (hm := Nat.sub_pos_of_lt ht_lt_n)
        have hstep' :
            expectedResidualObjective μ K Rtsvd fTrue η n (n - Nat.succ t) =
              expectedResidualObjective μ K Rtsvd fTrue η n (n - t) +
                (b * c * ((n - t : ℕ) : ℝ) ^ (-(p + q)) / (n : ℝ) +
                  (σ ^ 2) / (n : ℝ) ^ 2) := by
          have hrewrite : n - t - 1 = n - Nat.succ t := by
            omega
          have htmp :
              expectedResidualObjective μ K Rtsvd fTrue η n (n - t - 1) =
                expectedResidualObjective μ K Rtsvd fTrue η n (n - t) +
                  (b * c * ((n - t : ℕ) : ℝ) ^ (-(p + q)) / (n : ℝ) +
                    (σ ^ 2) / (n : ℝ) ^ 2) := by
            linarith
          simpa [hrewrite] using htmp
        have hSignalNonneg :
            0 ≤ b * c * ((n - t : ℕ) : ℝ) ^ (-(p + q)) / (n : ℝ) := by
          positivity
        have ih : ((t : ℝ) * (σ ^ 2)) / (n : ℝ) ^ 2 ≤
            expectedResidualObjective μ K Rtsvd fTrue η n (n - t) :=
          iht ht_le
        have htail :
            expectedResidualObjective μ K Rtsvd fTrue η n (n - t) +
                (σ ^ 2) / (n : ℝ) ^ 2 ≤
              expectedResidualObjective μ K Rtsvd fTrue η n (n - Nat.succ t) := by
          rw [hstep']
          linarith
        calc
          (((Nat.succ t : ℕ) : ℝ) * (σ ^ 2)) / (n : ℝ) ^ 2
              = ((t : ℝ) * (σ ^ 2)) / (n : ℝ) ^ 2 + (σ ^ 2) / (n : ℝ) ^ 2 := by
                  rw [Nat.cast_succ]
                  ring
          _ ≤ expectedResidualObjective μ K Rtsvd fTrue η n (n - t) +
                (σ ^ 2) / (n : ℝ) ^ 2 := by
                  gcongr
          _ ≤ expectedResidualObjective μ K Rtsvd fTrue η n (n - Nat.succ t) := htail
  -- Reindex the backward telescope by the gap length `n - m`.
  simpa [Nat.sub_sub_self (Nat.le_of_lt hm_lt)] using hAux (n - m) (Nat.sub_le _ _)

/-- Telescoping the residual numerator from a
sub-benchmark index `m` up to the benchmark floor produces a concrete cleared
lower bound with one `2 * σ^2` contribution per missing benchmark step. -/
private lemma optimalIndex_residualGap_lowerBound
    (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ]
    (K : ℕ → H →L[ℝ] F)
    (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
    (h_length : ∀ n, (S n).length = ⊤)
    (fTrue : H)
    (b c p q σ : ℝ)
    (η : ℕ → Ω → F)
    (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
    (n m : ℕ)
    (h_b : 0 < b)
    (h_c : 0 < c)
    (h_p : 1 < p)
    (h_q : 1 < q)
    (h_σ : 0 < σ)
    (h_noise_memLp : ∀ n, MeasureTheory.MemLp (η n) 2 μ)
    (h_noise_meanZero : ∀ n, ∫ ω, η n ω ∂μ = 0)
    (h_noise_modeVariance :
      ∀ n i,
        ∫ ω,
          (inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) i) : F) (η n ω)) ^ 2 ∂μ =
            σ ^ 2 / (n : ℝ))
    (h_singularDecay :
      ∀ n, (S n).HasAlgebraicSingularValueSquareDecay (h_length n) c p)
    (h_fourierDecay :
      ∀ n, (S n).HasAlgebraicFourierCoefficientSquareDecay (h_length n) fTrue b q)
    (h_tsvd : IsTsvdReconstructionFamily K S h_length Rtsvd)
    (hm_lt_beta : m < optimalIndex b c p q σ n)
    (h_optimalIndex_mem :
      optimalIndex b c p q σ n ∈ TsvdGcv.gcvAdmissibleIndexSet n) :
    2 * ((optimalIndex b c p q σ n - m : ℕ) : ℝ) * σ ^ 2 +
        ((n : ℝ) ^ 2) *
          expectedResidualObjective μ K Rtsvd fTrue η n (optimalIndex b c p q σ n) ≤
      ((n : ℝ) ^ 2) * expectedResidualObjective μ K Rtsvd fTrue η n m := by
  let β : ℕ := optimalIndex b c p q σ n
  let stepTerm : ℕ → ℝ := fun j ↦
    b * c * (j : ℝ) ^ (-(p + q)) / (n : ℝ) + (σ ^ 2) / (n : ℝ) ^ 2
  have hβ_lt : β < n := (TsvdGcv.mem_gcvAdmissibleIndexSet_iff n β).1 h_optimalIndex_mem |>.2
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le β) hβ_lt
  have htel :
      expectedResidualObjective μ K Rtsvd fTrue η n β +
          Finset.sum (Finset.Icc (m + 1) β) stepTerm ≤
        expectedResidualObjective μ K Rtsvd fTrue η n m :=
    expectedResidualObjective_telescope_lowerBound
      (μ := μ) (K := K) (S := S) (h_length := h_length) (fTrue := fTrue)
      (b := b) (c := c) (p := p) (q := q) (σ := σ) (η := η)
      (Rtsvd := Rtsvd) (n := n) (m := m) (k := β)
      (h_b := h_b) (h_c := h_c) (h_p := h_p) (h_q := h_q) (h_σ := h_σ)
      (h_noise_memLp := h_noise_memLp)
      (h_noise_meanZero := h_noise_meanZero)
      (h_noise_modeVariance := h_noise_modeVariance)
      (h_singularDecay := h_singularDecay) (h_fourierDecay := h_fourierDecay)
      (h_tsvd := h_tsvd) (Nat.le_of_lt hm_lt_beta) (Nat.le_of_lt hβ_lt)
  have hsum_lower :
      2 * ((β - m : ℕ) : ℝ) * σ ^ 2 ≤
        (n : ℝ) ^ 2 * Finset.sum (Finset.Icc (m + 1) β) stepTerm := by
    have hterm_lower :
        ∀ j ∈ Finset.Icc (m + 1) β, 2 * σ ^ 2 ≤ (n : ℝ) ^ 2 * stepTerm j := by
      intro j hj
      have hj_bounds : m + 1 ≤ j ∧ j ≤ β := by
        simpa [Finset.mem_Icc] using hj
      have hj_pos : 0 < j := lt_of_lt_of_le (Nat.succ_pos _) hj_bounds.1
      have hsignal :
          (σ ^ 2) / (n : ℝ) ^ 2 ≤ b * c * (j : ℝ) ^ (-(p + q)) / (n : ℝ) :=
        noiseScale_le_signalScale_of_le_optimalIndex
          (b := b) (c := c) (p := p) (q := q) (σ := σ) (n := n) (j := j)
          (h_b := h_b) (h_c := h_c) (h_p := h_p) (h_q := h_q) (h_σ := h_σ)
          (hn := hn) (hj_pos := hj_pos) (h_init := by simpa [β] using hj_bounds.2)
      have hsignal_cleared :
          σ ^ 2 ≤ (n : ℝ) ^ 2 * (b * c * (j : ℝ) ^ (-(p + q)) / (n : ℝ)) := by
        calc
          σ ^ 2 = (n : ℝ) ^ 2 * ((σ ^ 2) / (n : ℝ) ^ 2) := by
                field_simp [pow_two, (show (n : ℝ) ≠ 0 by exact_mod_cast Nat.ne_of_gt hn)]
          _ ≤ (n : ℝ) ^ 2 * (b * c * (j : ℝ) ^ (-(p + q)) / (n : ℝ)) := by
                exact mul_le_mul_of_nonneg_left hsignal (by positivity)
      have hnoise_cleared :
          σ ^ 2 = (n : ℝ) ^ 2 * ((σ ^ 2) / (n : ℝ) ^ 2) := by
        field_simp [pow_two, (show (n : ℝ) ≠ 0 by exact_mod_cast Nat.ne_of_gt hn)]
      -- Each missing benchmark step contributes at least one signal-scale term
      -- and one noise-scale term after clearing the common `n^-2` factor.
      dsimp [stepTerm]
      nlinarith [hsignal_cleared, hnoise_cleared]
    have hsum_lower' :
        Finset.sum (Finset.Icc (m + 1) β) (fun _ ↦ 2 * σ ^ 2) ≤
          Finset.sum (Finset.Icc (m + 1) β) (fun j ↦ (n : ℝ) ^ 2 * stepTerm j) :=
      Finset.sum_le_sum fun j hj ↦ hterm_lower j hj
    have hconst :
        Finset.sum (Finset.Icc (m + 1) β) (fun _ ↦ 2 * σ ^ 2) =
          2 * ((β - m : ℕ) : ℝ) * σ ^ 2 := by
      have hcard : 1 + β - (m + 1) = β - m := by
        omega
      have hsum_const :
          Finset.sum (Finset.Icc (m + 1) β) (fun _ ↦ 2 * σ ^ 2) =
            (((Finset.Icc (m + 1) β).card : ℕ) : ℝ) * (2 * σ ^ 2) := by
        simpa [nsmul_eq_mul] using
          (Finset.sum_eq_card_nsmul
            (s := Finset.Icc (m + 1) β)
            (f := fun _ : ℕ ↦ 2 * σ ^ 2)
            (b := 2 * σ ^ 2)
            (fun _ _ ↦ rfl))
      have hcard_nat : (Finset.Icc (m + 1) β).card = β + 1 - (m + 1) := by
        simp
      rw [hsum_const, hcard_nat]
      simp [hcard, mul_comm, mul_left_comm, mul_assoc]
    have hscaled :
        Finset.sum (Finset.Icc (m + 1) β) (fun j ↦ (n : ℝ) ^ 2 * stepTerm j) =
          (n : ℝ) ^ 2 * Finset.sum (Finset.Icc (m + 1) β) stepTerm := by
      symm
      rw [Finset.mul_sum]
    simpa [hconst, hscaled] using hsum_lower'
  have htel_cleared :
      ((n : ℝ) ^ 2) * expectedResidualObjective μ K Rtsvd fTrue η n β +
          ((n : ℝ) ^ 2) * Finset.sum (Finset.Icc (m + 1) β) stepTerm ≤
        ((n : ℝ) ^ 2) * expectedResidualObjective μ K Rtsvd fTrue η n m := by
    have hmul := mul_le_mul_of_nonneg_left htel (show 0 ≤ (n : ℝ) ^ 2 by positivity)
    simpa [mul_add, add_mul, stepTerm, mul_assoc, mul_left_comm, mul_comm] using hmul
  -- Combine the cleared telescope with the per-step `2 * σ^2` lower bound.
  have hfinal :
      2 * ((β - m : ℕ) : ℝ) * σ ^ 2 +
          ((n : ℝ) ^ 2) * expectedResidualObjective μ K Rtsvd fTrue η n β ≤
        ((n : ℝ) ^ 2) * expectedResidualObjective μ K Rtsvd fTrue η n m := by
    nlinarith [htel_cleared, hsum_lower]
  simpa [β] using hfinal

/-- Every truncation level `k` below the benchmark
inherits the same cleared `2 * σ^2` residual-gap lower bound from any earlier
index `m`. -/
lemma residualGap_lowerBound_of_le_optimalIndex
    (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ]
    (K : ℕ → H →L[ℝ] F)
    (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
    (h_length : ∀ n, (S n).length = ⊤)
    (fTrue : H)
    (b c p q σ : ℝ)
    (η : ℕ → Ω → F)
    (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
    (n m k : ℕ)
    (h_b : 0 < b)
    (h_c : 0 < c)
    (h_p : 1 < p)
    (h_q : 1 < q)
    (h_σ : 0 < σ)
    (h_noise_memLp : ∀ n, MeasureTheory.MemLp (η n) 2 μ)
    (h_noise_meanZero : ∀ n, ∫ ω, η n ω ∂μ = 0)
    (h_noise_modeVariance :
      ∀ n i,
        ∫ ω,
          (inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) i) : F) (η n ω)) ^ 2 ∂μ =
            σ ^ 2 / (n : ℝ))
    (h_singularDecay :
      ∀ n, (S n).HasAlgebraicSingularValueSquareDecay (h_length n) c p)
    (h_fourierDecay :
      ∀ n, (S n).HasAlgebraicFourierCoefficientSquareDecay (h_length n) fTrue b q)
    (h_tsvd : IsTsvdReconstructionFamily K S h_length Rtsvd)
    (hmk : m ≤ k)
    (hkβ : k ≤ optimalIndex b c p q σ n)
    (h_optimalIndex_mem :
      optimalIndex b c p q σ n ∈ TsvdGcv.gcvAdmissibleIndexSet n) :
    2 * ((k - m : ℕ) : ℝ) * σ ^ 2 +
        ((n : ℝ) ^ 2) * expectedResidualObjective μ K Rtsvd fTrue η n k ≤
      ((n : ℝ) ^ 2) * expectedResidualObjective μ K Rtsvd fTrue η n m := by
  let β : ℕ := optimalIndex b c p q σ n
  let stepTerm : ℕ → ℝ := fun j ↦
    b * c * (j : ℝ) ^ (-(p + q)) / (n : ℝ) + (σ ^ 2) / (n : ℝ) ^ 2
  have hβ_lt : β < n :=
    (TsvdGcv.mem_gcvAdmissibleIndexSet_iff n β).1 h_optimalIndex_mem |>.2
  have hk_le_n : k ≤ n := le_trans hkβ (Nat.le_of_lt hβ_lt)
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le β) hβ_lt
  have htel :
      expectedResidualObjective μ K Rtsvd fTrue η n k +
          Finset.sum (Finset.Icc (m + 1) k) stepTerm ≤
        expectedResidualObjective μ K Rtsvd fTrue η n m :=
    expectedResidualObjective_telescope_lowerBound
      (μ := μ) (K := K) (S := S) (h_length := h_length) (fTrue := fTrue)
      (b := b) (c := c) (p := p) (q := q) (σ := σ) (η := η)
      (Rtsvd := Rtsvd) (n := n) (m := m) (k := k)
      (h_b := h_b) (h_c := h_c) (h_p := h_p) (h_q := h_q) (h_σ := h_σ)
      (h_noise_memLp := h_noise_memLp)
      (h_noise_meanZero := h_noise_meanZero)
      (h_noise_modeVariance := h_noise_modeVariance)
      (h_singularDecay := h_singularDecay) (h_fourierDecay := h_fourierDecay)
      (h_tsvd := h_tsvd) hmk hk_le_n
  have hsum_lower :
      2 * ((k - m : ℕ) : ℝ) * σ ^ 2 ≤
        (n : ℝ) ^ 2 * Finset.sum (Finset.Icc (m + 1) k) stepTerm := by
    have hterm_lower :
        ∀ j ∈ Finset.Icc (m + 1) k, 2 * σ ^ 2 ≤ (n : ℝ) ^ 2 * stepTerm j := by
      intro j hj
      have hj_bounds : m + 1 ≤ j ∧ j ≤ k := by
        simpa [Finset.mem_Icc] using hj
      have hj_pos : 0 < j := lt_of_lt_of_le (Nat.succ_pos _) hj_bounds.1
      have hsignal :
          (σ ^ 2) / (n : ℝ) ^ 2 ≤ b * c * (j : ℝ) ^ (-(p + q)) / (n : ℝ) :=
        noiseScale_le_signalScale_of_le_optimalIndex
          (b := b) (c := c) (p := p) (q := q) (σ := σ) (n := n) (j := j)
          (h_b := h_b) (h_c := h_c) (h_p := h_p) (h_q := h_q) (h_σ := h_σ)
          (hn := hn) (hj_pos := hj_pos)
          (h_init := le_trans hj_bounds.2 hkβ)
      have hsignal_cleared :
          σ ^ 2 ≤ (n : ℝ) ^ 2 * (b * c * (j : ℝ) ^ (-(p + q)) / (n : ℝ)) := by
        calc
          σ ^ 2 = (n : ℝ) ^ 2 * ((σ ^ 2) / (n : ℝ) ^ 2) := by
                field_simp [pow_two, (show (n : ℝ) ≠ 0 by exact_mod_cast Nat.ne_of_gt hn)]
          _ ≤ (n : ℝ) ^ 2 * (b * c * (j : ℝ) ^ (-(p + q)) / (n : ℝ)) := by
                exact mul_le_mul_of_nonneg_left hsignal (by positivity)
      have hnoise_cleared :
          σ ^ 2 = (n : ℝ) ^ 2 * ((σ ^ 2) / (n : ℝ) ^ 2) := by
        field_simp [pow_two, (show (n : ℝ) ≠ 0 by exact_mod_cast Nat.ne_of_gt hn)]
      -- Each sub-benchmark step up to `k` still contributes one signal-scale
      -- term and one noise-scale term after clearing the common `n^-2` factor.
      dsimp [stepTerm]
      nlinarith [hsignal_cleared, hnoise_cleared]
    have hsum_lower' :
        Finset.sum (Finset.Icc (m + 1) k) (fun _ ↦ 2 * σ ^ 2) ≤
          Finset.sum (Finset.Icc (m + 1) k) (fun j ↦ (n : ℝ) ^ 2 * stepTerm j) :=
      Finset.sum_le_sum fun j hj ↦ hterm_lower j hj
    have hconst :
        Finset.sum (Finset.Icc (m + 1) k) (fun _ ↦ 2 * σ ^ 2) =
          2 * ((k - m : ℕ) : ℝ) * σ ^ 2 := by
      have hcard : 1 + k - (m + 1) = k - m := by
        omega
      have hsum_const :
          Finset.sum (Finset.Icc (m + 1) k) (fun _ ↦ 2 * σ ^ 2) =
            (((Finset.Icc (m + 1) k).card : ℕ) : ℝ) * (2 * σ ^ 2) := by
        simpa [nsmul_eq_mul] using
          (Finset.sum_eq_card_nsmul
            (s := Finset.Icc (m + 1) k)
            (f := fun _ : ℕ ↦ 2 * σ ^ 2)
            (b := 2 * σ ^ 2)
            (fun _ _ ↦ rfl))
      have hcard_nat : (Finset.Icc (m + 1) k).card = k + 1 - (m + 1) := by
        simp
      rw [hsum_const, hcard_nat]
      simp [hcard, mul_comm, mul_left_comm, mul_assoc]
    have hscaled :
        Finset.sum (Finset.Icc (m + 1) k) (fun j ↦ (n : ℝ) ^ 2 * stepTerm j) =
          (n : ℝ) ^ 2 * Finset.sum (Finset.Icc (m + 1) k) stepTerm := by
      symm
      rw [Finset.mul_sum]
    simpa [hconst, hscaled] using hsum_lower'
  have htel_cleared :
      ((n : ℝ) ^ 2) * expectedResidualObjective μ K Rtsvd fTrue η n k +
          ((n : ℝ) ^ 2) * Finset.sum (Finset.Icc (m + 1) k) stepTerm ≤
        ((n : ℝ) ^ 2) * expectedResidualObjective μ K Rtsvd fTrue η n m := by
    have hmul := mul_le_mul_of_nonneg_left htel (show 0 ≤ (n : ℝ) ^ 2 by positivity)
    simpa [mul_add, add_mul, stepTerm, mul_assoc, mul_left_comm, mul_comm] using hmul
  -- Combine the cleared telescope with the per-step `2 * σ^2` lower bound.
  nlinarith [htel_cleared, hsum_lower]

/-- At the benchmark index, the cleared residual
numerator already contains the full denominator-gap noise window. -/
private lemma optimalIndex_residualGapNoiseLowerBound
    (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ]
    (K : ℕ → H →L[ℝ] F)
    (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
    (h_length : ∀ n, (S n).length = ⊤)
    (fTrue : H)
    (b c p q σ : ℝ)
    (η : ℕ → Ω → F)
    (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
    (n : ℕ)
    (h_b : 0 < b)
    (h_c : 0 < c)
    (h_p : 1 < p)
    (h_q : 1 < q)
    (h_σ : 0 < σ)
    (h_noise_memLp : ∀ n, MeasureTheory.MemLp (η n) 2 μ)
    (h_noise_meanZero : ∀ n, ∫ ω, η n ω ∂μ = 0)
    (h_noise_modeVariance :
      ∀ n i,
        ∫ ω,
          (inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) i) : F) (η n ω)) ^ 2 ∂μ =
            σ ^ 2 / (n : ℝ))
    (h_singularDecay :
      ∀ n, (S n).HasAlgebraicSingularValueSquareDecay (h_length n) c p)
    (h_fourierDecay :
      ∀ n, (S n).HasAlgebraicFourierCoefficientSquareDecay (h_length n) fTrue b q)
    (h_tsvd : IsTsvdReconstructionFamily K S h_length Rtsvd)
    (h_optimalIndex_mem :
      optimalIndex b c p q σ n ∈ TsvdGcv.gcvAdmissibleIndexSet n) :
    ((n - optimalIndex b c p q σ n : ℕ) : ℝ) * σ ^ 2 ≤
      (n : ℝ) ^ 2 * expectedResidualObjective μ K Rtsvd fTrue η n (optimalIndex b c p q σ n) := by
  have hβ_lt :
      optimalIndex b c p q σ n < n :=
    (TsvdGcv.mem_gcvAdmissibleIndexSet_iff n (optimalIndex b c p q σ n)).1 h_optimalIndex_mem |>.2
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hβ_lt
  have hnoise_window :
      (((n - optimalIndex b c p q σ n : ℕ) : ℝ) * σ ^ 2) / (n : ℝ) ^ 2 ≤
        expectedResidualObjective μ K Rtsvd fTrue η n (optimalIndex b c p q σ n) :=
    expectedResidualObjective_noiseWindow_lowerBound
      (μ := μ) (K := K) (S := S) (h_length := h_length) (fTrue := fTrue)
      (b := b) (c := c) (p := p) (q := q) (σ := σ) (η := η)
      (Rtsvd := Rtsvd) (n := n) (m := optimalIndex b c p q σ n)
      (h_b := h_b) (h_c := h_c) (h_p := h_p) (h_q := h_q) (h_σ := h_σ)
      (h_noise_memLp := h_noise_memLp)
      (h_noise_meanZero := h_noise_meanZero)
      (h_noise_modeVariance := h_noise_modeVariance)
      (h_singularDecay := h_singularDecay) (h_fourierDecay := h_fourierDecay)
      (h_tsvd := h_tsvd) hβ_lt
  have hmul :=
    mul_le_mul_of_nonneg_left hnoise_window (show 0 ≤ (n : ℝ) ^ 2 by positivity)
  -- Clear the common `n^-2` factor once so later benchmark-gap arguments can
  -- compare against the numerator in its stable spelling.
  have htmp := hmul
  field_simp [pow_two, (show (n : ℝ) ≠ 0 by exact_mod_cast Nat.ne_of_gt hn)] at htmp
  simpa [mul_comm, mul_left_comm, mul_assoc] using htmp

/-- Clearing the telescope from `k` up to the top
index `n` separates the residual numerator into the explicit noise window, the
finite signal tail on `Finset.Icc (k + 1) n`, and the terminal residual at
full truncation. -/
lemma residualToDataSize_eq_noiseWindow_addSignalTail
    (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ]
    (K : ℕ → H →L[ℝ] F)
    (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
    (h_length : ∀ n, (S n).length = ⊤)
    (fTrue : H)
    (b c p q σ : ℝ)
    (η : ℕ → Ω → F)
    (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
    (n k : ℕ)
    (h_b : 0 < b)
    (h_c : 0 < c)
    (h_p : 1 < p)
    (h_q : 1 < q)
    (h_σ : 0 < σ)
    (h_noise_memLp : ∀ n, MeasureTheory.MemLp (η n) 2 μ)
    (h_noise_meanZero : ∀ n, ∫ ω, η n ω ∂μ = 0)
    (h_noise_modeVariance :
      ∀ n i,
        ∫ ω,
          (inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) i) : F) (η n ω)) ^ 2 ∂μ =
            σ ^ 2 / (n : ℝ))
    (h_singularDecay :
      ∀ n, (S n).HasAlgebraicSingularValueSquareDecay (h_length n) c p)
    (h_fourierDecay :
      ∀ n, (S n).HasAlgebraicFourierCoefficientSquareDecay (h_length n) fTrue b q)
    (h_tsvd : IsTsvdReconstructionFamily K S h_length Rtsvd)
    (hk_le_n : k ≤ n) :
    ((n : ℝ) ^ 2) * expectedResidualObjective μ K Rtsvd fTrue η n k =
      (((n - k : ℕ) : ℝ) * σ ^ 2) +
        (n : ℝ) *
          Finset.sum (Finset.Icc (k + 1) n) (fun j ↦ b * c * (j : ℝ) ^ (-(p + q))) +
        ((n : ℝ) ^ 2) * expectedResidualObjective μ K Rtsvd fTrue η n n := by
  by_cases hn : n = 0
  · have hk_zero : k = 0 := by omega
    subst hk_zero
    -- When `n = 0`, the cleared numerator and both interval terms collapse.
    simp [hn]
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have hn_ne : (n : ℝ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt hn_pos
    have htel :
        expectedResidualObjective μ K Rtsvd fTrue η n k =
          expectedResidualObjective μ K Rtsvd fTrue η n n +
            Finset.sum (Finset.Icc (k + 1) n) (fun j ↦
              b * c * (j : ℝ) ^ (-(p + q)) / (n : ℝ) + (σ ^ 2) / (n : ℝ) ^ 2) :=
      expectedResidualObjective_telescope_eq
        (μ := μ) (K := K) (S := S) (h_length := h_length) (fTrue := fTrue)
        (b := b) (c := c) (p := p) (q := q) (σ := σ) (η := η) (Rtsvd := Rtsvd)
        (n := n) (m := k) (k := n)
        (h_b := h_b) (h_c := h_c) (h_p := h_p) (h_q := h_q) (h_σ := h_σ)
        (h_noise_memLp := h_noise_memLp)
        (h_noise_meanZero := h_noise_meanZero)
        (h_noise_modeVariance := h_noise_modeVariance)
        (h_singularDecay := h_singularDecay) (h_fourierDecay := h_fourierDecay)
        (h_tsvd := h_tsvd) hk_le_n (Nat.le_refl _)
    have hsum :
        ((n : ℝ) ^ 2) *
            Finset.sum (Finset.Icc (k + 1) n) (fun j ↦
              b * c * (j : ℝ) ^ (-(p + q)) / (n : ℝ) + (σ ^ 2) / (n : ℝ) ^ 2) =
          (n : ℝ) *
              Finset.sum (Finset.Icc (k + 1) n) (fun j ↦ b * c * (j : ℝ) ^ (-(p + q))) +
            (((n - k : ℕ) : ℝ) * σ ^ 2) := by
      have hterm :
          ∀ j,
            (n : ℝ) ^ 2 *
                (b * c * (j : ℝ) ^ (-(p + q)) / (n : ℝ) + (σ ^ 2) / (n : ℝ) ^ 2) =
              (n : ℝ) * (b * c * (j : ℝ) ^ (-(p + q))) + σ ^ 2 := by
        intro j
        field_simp [pow_two, hn_ne]
      have hconst :
          Finset.sum (Finset.Icc (k + 1) n) (fun _ ↦ σ ^ 2) =
            (((n - k : ℕ) : ℝ) * σ ^ 2) := by
        have hcard : 1 + n - (k + 1) = n - k := by
          omega
        have hsum_const :
            Finset.sum (Finset.Icc (k + 1) n) (fun _ ↦ σ ^ 2) =
              (((Finset.Icc (k + 1) n).card : ℕ) : ℝ) * σ ^ 2 := by
          simpa [nsmul_eq_mul] using
            (Finset.sum_eq_card_nsmul
              (s := Finset.Icc (k + 1) n)
              (f := fun _ : ℕ ↦ σ ^ 2)
              (b := σ ^ 2)
              (fun _ _ ↦ rfl))
        have hcard_nat : (Finset.Icc (k + 1) n).card = n + 1 - (k + 1) := by
          simp
        rw [hsum_const, hcard_nat]
        simp [hcard, mul_comm, mul_left_comm, mul_assoc]
      -- Clear the common `n^-2` factor once and split the resulting sum into
      -- its signal and constant-noise pieces.
      calc
        ((n : ℝ) ^ 2) *
            Finset.sum (Finset.Icc (k + 1) n) (fun j ↦
              b * c * (j : ℝ) ^ (-(p + q)) / (n : ℝ) + (σ ^ 2) / (n : ℝ) ^ 2)
            =
          Finset.sum (Finset.Icc (k + 1) n) (fun j ↦
            (n : ℝ) ^ 2 *
              (b * c * (j : ℝ) ^ (-(p + q)) / (n : ℝ) + (σ ^ 2) / (n : ℝ) ^ 2)) := by
              rw [Finset.mul_sum]
        _ =
          Finset.sum (Finset.Icc (k + 1) n) (fun j ↦
            (n : ℝ) * (b * c * (j : ℝ) ^ (-(p + q))) + σ ^ 2) := by
              refine Finset.sum_congr rfl ?_
              intro j _
              exact hterm j
        _ =
          (n : ℝ) *
              Finset.sum (Finset.Icc (k + 1) n) (fun j ↦ b * c * (j : ℝ) ^ (-(p + q))) +
            Finset.sum (Finset.Icc (k + 1) n) (fun _ ↦ σ ^ 2) := by
              rw [Finset.sum_add_distrib, Finset.mul_sum]
        _ =
          (n : ℝ) *
              Finset.sum (Finset.Icc (k + 1) n) (fun j ↦ b * c * (j : ℝ) ^ (-(p + q))) +
            (((n - k : ℕ) : ℝ) * σ ^ 2) := by
              rw [hconst]
    -- Rewrite the telescope once, then keep the cleared residual numerator in
    -- the explicit noise-window plus signal-tail spelling.
    calc
      ((n : ℝ) ^ 2) * expectedResidualObjective μ K Rtsvd fTrue η n k
          =
        ((n : ℝ) ^ 2) * expectedResidualObjective μ K Rtsvd fTrue η n n +
          ((n : ℝ) ^ 2) *
            Finset.sum (Finset.Icc (k + 1) n) (fun j ↦
              b * c * (j : ℝ) ^ (-(p + q)) / (n : ℝ) + (σ ^ 2) / (n : ℝ) ^ 2) := by
              rw [htel, mul_add]
      _ =
        ((n : ℝ) ^ 2) * expectedResidualObjective μ K Rtsvd fTrue η n n +
          ((n : ℝ) *
              Finset.sum (Finset.Icc (k + 1) n) (fun j ↦ b * c * (j : ℝ) ^ (-(p + q))) +
            (((n - k : ℕ) : ℝ) * σ ^ 2)) := by
              rw [hsum]
      _ =
        (((n - k : ℕ) : ℝ) * σ ^ 2) +
          (n : ℝ) *
            Finset.sum (Finset.Icc (k + 1) n) (fun j ↦ b * c * (j : ℝ) ^ (-(p + q))) +
          ((n : ℝ) ^ 2) * expectedResidualObjective μ K Rtsvd fTrue η n n := by
            ring

/-- At a benchmark cutoff below the sample size, the cleared residual numerator
is bounded by twice the omitted-mode noise window plus the cleared full-cutoff residual. -/
lemma optimalIndex_residual_upperBound
    (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ]
    (K : ℕ → H →L[ℝ] F)
    (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
    (h_length : ∀ n, (S n).length = ⊤)
    (fTrue : H)
    (b c p q σ : ℝ)
    (η : ℕ → Ω → F)
    (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
    (n : ℕ)
    (h_b : 0 < b)
    (h_c : 0 < c)
    (h_p : 1 < p)
    (h_q : 1 < q)
    (h_σ : 0 < σ)
    (h_noise_memLp : ∀ n, MeasureTheory.MemLp (η n) 2 μ)
    (h_noise_meanZero : ∀ n, ∫ ω, η n ω ∂μ = 0)
    (h_noise_modeVariance :
      ∀ n i,
        ∫ ω,
          (inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) i) : F) (η n ω)) ^ 2 ∂μ =
            σ ^ 2 / (n : ℝ))
    (h_singularDecay :
      ∀ n, (S n).HasAlgebraicSingularValueSquareDecay (h_length n) c p)
    (h_fourierDecay :
      ∀ n, (S n).HasAlgebraicFourierCoefficientSquareDecay (h_length n) fTrue b q)
    (h_tsvd : IsTsvdReconstructionFamily K S h_length Rtsvd)
    (h_optimalIndex_mem :
      optimalIndex b c p q σ n ∈ TsvdGcv.gcvAdmissibleIndexSet n) :
    ((n : ℝ) ^ 2) * expectedResidualObjective μ K Rtsvd fTrue η n (optimalIndex b c p q σ n) ≤
      2 * (((n - optimalIndex b c p q σ n : ℕ) : ℝ) * σ ^ 2) +
        ((n : ℝ) ^ 2) * expectedResidualObjective μ K Rtsvd fTrue η n n := by
  let β : ℕ := optimalIndex b c p q σ n
  have hβ_lt : β < n :=
    (TsvdGcv.mem_gcvAdmissibleIndexSet_iff n β).1 h_optimalIndex_mem |>.2
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le β) hβ_lt
  have hn_ne : (n : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt hn
  have hdecomp :
      ((n : ℝ) ^ 2) * expectedResidualObjective μ K Rtsvd fTrue η n β =
        (((n - β : ℕ) : ℝ) * σ ^ 2) +
          (n : ℝ) *
            Finset.sum (Finset.Icc (β + 1) n) (fun j ↦ b * c * (j : ℝ) ^ (-(p + q))) +
          ((n : ℝ) ^ 2) * expectedResidualObjective μ K Rtsvd fTrue η n n :=
    residualToDataSize_eq_noiseWindow_addSignalTail
      (μ := μ) (K := K) (S := S) (h_length := h_length) (fTrue := fTrue)
      (b := b) (c := c) (p := p) (q := q) (σ := σ) (η := η) (Rtsvd := Rtsvd)
      (n := n) (k := β) (h_b := h_b) (h_c := h_c) (h_p := h_p) (h_q := h_q)
      (h_σ := h_σ) (h_noise_memLp := h_noise_memLp)
      (h_noise_meanZero := h_noise_meanZero)
      (h_noise_modeVariance := h_noise_modeVariance)
      (h_singularDecay := h_singularDecay) (h_fourierDecay := h_fourierDecay)
      (h_tsvd := h_tsvd) (Nat.le_of_lt hβ_lt)
  have htail :
      (n : ℝ) *
          Finset.sum (Finset.Icc (β + 1) n) (fun j ↦ b * c * (j : ℝ) ^ (-(p + q))) ≤
        (((n - β : ℕ) : ℝ) * σ ^ 2) := by
    have hterm :
        ∀ j ∈ Finset.Icc (β + 1) n, (n : ℝ) * (b * c * (j : ℝ) ^ (-(p + q))) ≤ σ ^ 2 := by
      intro j hj
      have hj_bounds : β + 1 ≤ j ∧ j ≤ n := by
        simpa [Finset.mem_Icc] using hj
      have hj_tail : β < j := lt_of_lt_of_le (Nat.lt_succ_self _) hj_bounds.1
      have htail_term :
          b * c * (j : ℝ) ^ (-(p + q)) / (n : ℝ) ≤ (σ ^ 2) / (n : ℝ) ^ 2 :=
        signalScale_le_noiseScale_of_optimalIndex_lt
          (b := b) (c := c) (p := p) (q := q) (σ := σ) (n := n) (j := j)
          (h_b := h_b) (h_c := h_c) (h_p := h_p) (h_q := h_q) (h_σ := h_σ)
          (hn := hn) (h_tail := by simpa [β] using hj_tail)
      have hscaled :=
        mul_le_mul_of_nonneg_left htail_term (show 0 ≤ (n : ℝ) ^ 2 by positivity)
      calc
        (n : ℝ) * (b * c * (j : ℝ) ^ (-(p + q)))
            = (n : ℝ) ^ 2 * (b * c * (j : ℝ) ^ (-(p + q)) / (n : ℝ)) := by
                field_simp [pow_two, hn_ne]
        _ ≤ (n : ℝ) ^ 2 * ((σ ^ 2) / (n : ℝ) ^ 2) := hscaled
        _ = σ ^ 2 := by
              field_simp [pow_two, hn_ne]
    have hsum_le :
        Finset.sum (Finset.Icc (β + 1) n) (fun j ↦ (n : ℝ) * (b * c * (j : ℝ) ^ (-(p + q)))) ≤
          Finset.sum (Finset.Icc (β + 1) n) (fun _ ↦ σ ^ 2) :=
      Finset.sum_le_sum fun j hj ↦ hterm j hj
    have hconst :
        Finset.sum (Finset.Icc (β + 1) n) (fun _ ↦ σ ^ 2) =
          (((n - β : ℕ) : ℝ) * σ ^ 2) := by
      have hcard : 1 + n - (β + 1) = n - β := by
        omega
      have hsum_const :
          Finset.sum (Finset.Icc (β + 1) n) (fun _ ↦ σ ^ 2) =
            (((Finset.Icc (β + 1) n).card : ℕ) : ℝ) * σ ^ 2 := by
        simpa [nsmul_eq_mul] using
          (Finset.sum_eq_card_nsmul
            (s := Finset.Icc (β + 1) n)
            (f := fun _ : ℕ ↦ σ ^ 2)
            (b := σ ^ 2)
            (fun _ _ ↦ rfl))
      have hcard_nat : (Finset.Icc (β + 1) n).card = n + 1 - (β + 1) := by
        simp
      rw [hsum_const, hcard_nat]
      simp [hcard, mul_comm, mul_left_comm, mul_assoc]
    -- Sum the pointwise tail estimate over the whole benchmark tail window.
    calc
      (n : ℝ) *
          Finset.sum (Finset.Icc (β + 1) n) (fun j ↦ b * c * (j : ℝ) ^ (-(p + q)))
          =
        Finset.sum (Finset.Icc (β + 1) n) (fun j ↦ (n : ℝ) * (b * c * (j : ℝ) ^ (-(p + q)))) := by
            rw [Finset.mul_sum]
      _ ≤ Finset.sum (Finset.Icc (β + 1) n) (fun _ ↦ σ ^ 2) := hsum_le
      _ = (((n - β : ℕ) : ℝ) * σ ^ 2) := hconst
  -- Rewrite the benchmark numerator into the stable top-index decomposition
  -- and bound the remaining tail signal by one extra noise window.
  calc
    ((n : ℝ) ^ 2) * expectedResidualObjective μ K Rtsvd fTrue η n β
        =
      (((n - β : ℕ) : ℝ) * σ ^ 2) +
        (n : ℝ) *
          Finset.sum (Finset.Icc (β + 1) n) (fun j ↦ b * c * (j : ℝ) ^ (-(p + q))) +
        ((n : ℝ) ^ 2) * expectedResidualObjective μ K Rtsvd fTrue η n n := hdecomp
    _ ≤
      (((n - β : ℕ) : ℝ) * σ ^ 2) + (((n - β : ℕ) : ℝ) * σ ^ 2) +
        ((n : ℝ) ^ 2) * expectedResidualObjective μ K Rtsvd fTrue η n n := by
          gcongr
    _ =
      2 * (((n - β : ℕ) : ℝ) * σ ^ 2) +
        ((n : ℝ) ^ 2) * expectedResidualObjective μ K Rtsvd fTrue η n n := by
          ring

end

end TsvdGcv

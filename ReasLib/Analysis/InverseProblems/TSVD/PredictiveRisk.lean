/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, ReasBook Team, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import ReasLib.Analysis.InverseProblems.EstimationError
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Order.Filter.Extr
public import ReasLib.Analysis.InverseProblems.SingularFourierDecay
public import ReasLib.Analysis.InverseProblems.SingularValueDecay
public import ReasLib.Analysis.InverseProblems.TSVD.Benchmark
public import ReasLib.Analysis.InverseProblems.TSVD.OptimalIndexBalance
public import ReasLib.Analysis.InverseProblems.TSVD.EstimationObjective
public import ReasLib.Analysis.InverseProblems.TSVD.Reconstruction
import ReasLib.Order.Minimizer.FiniteDifference
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Predictive risk for truncated singular value decomposition

The expected predictive risk integrates the squared norm of the forward image of
the reconstruction error divided by the data size, for each truncation index.
A one-mode increment is determined by the noise second moment and the squared
signal coefficient in that mode. Exact algebraic decay and normalized
second moments in the observed modes give eventual exclusion of the endpoints.
-/

public section

noncomputable section

namespace TsvdEstimation

universe u v w

section

variable {Ω : Type u} [MeasurableSpace Ω]
variable {H : Type v} {F : Type w}
variable [NormedAddCommGroup H] [NormedSpace ℝ H]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- At data size `n` and truncation index `m`, the expected predictive risk is the
Bochner integral against `μ` of the squared norm of the forward image under `K n`
of the reconstruction error for `R n m`, `fTrue`, and noise `η n`, divided inside
the integrand by `n`. -/
@[expose] def expectedPredictiveRiskObjective
    (μ : MeasureTheory.Measure Ω)
    (K : ℕ → H →L[ℝ] F)
    (R : ℕ → ℕ → F →L[ℝ] H)
    (fTrue : H) (η : ℕ → Ω → F) : ℕ → ℕ → ℝ :=
  fun n m ↦
    ∫ ω, ‖K n (FilterRegularization.estimationError (R n m) (K n) fTrue (η n ω))‖ ^ 2 / (n : ℝ) ∂μ

/-- The expected predictive-risk objective evaluated at `n` and `m` equals the
integral against `μ` of the squared forward reconstruction error divided by
the data size `n` inside the integrand. -/
@[simp] theorem expectedPredictiveRiskObjective_apply
    (μ : MeasureTheory.Measure Ω)
    (K : ℕ → H →L[ℝ] F)
    (R : ℕ → ℕ → F →L[ℝ] H)
    (fTrue : H) (η : ℕ → Ω → F)
    (n m : ℕ) :
    expectedPredictiveRiskObjective μ K R fTrue η n m =
      ∫ ω,
        ‖K n (FilterRegularization.estimationError (R n m) (K n) fTrue (η n ω))‖ ^ 2 /
          (n : ℝ) ∂μ := by
  rfl

end

open scoped TsvdEstimation.Notation Topology
open Filter MeasureTheory

section

variable {Ω : Type u} [MeasurableSpace Ω]
variable {H : Type v} {F : Type w}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
variable (μ : Measure Ω) [IsProbabilityMeasure μ]
variable (K : ℕ → H →L[ℝ] F)
variable (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
variable (h_length : ∀ n, (S n).length = ⊤)
variable (fTrue : H) (b c p q σ : ℝ)
variable (η : ℕ → Ω → F)
variable (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
variable (h_tsvd : IsTsvdReconstructionFamily K S h_length Rtsvd)

private lemma predictiveRisk_signalCoefficient_sq (n : ℕ) (j : (S n).Index) :
    (inner ℝ ((S n).leftBasis j : F) (K n fTrue)) ^ 2 =
      (S n).singularValue j ^ 2 * (inner ℝ ((S n).rightBasis j : H) fTrue) ^ 2 := by
  rw [← ContinuousLinearMap.adjoint_inner_left, (S n).adjoint_map_left,
    real_inner_smul_left]
  simp only [RCLike.ofReal_real_eq_id, id_eq, mul_pow]

include h_tsvd in
/-- For a TSVD reconstruction and an arbitrary perturbation, increasing the
cutoff from `m - 1` to `m` replaces the squared right-mode signal coefficient
weighted by the squared singular value with the squared left-mode noise
coefficient. Only the newly added mode contributes to the change. -/
theorem predictiveRiskStep_pointwise
    {n m : ℕ} (hm : 0 < m) (noise : F) :
    ‖K n (FilterRegularization.estimationError (Rtsvd n m) (K n) fTrue noise)‖ ^ 2 -
      ‖K n (FilterRegularization.estimationError (Rtsvd n (m - 1)) (K n) fTrue noise)‖ ^ 2 =
    -((S n).singularValue ((S n).natIndex (h_length n) (m - 1)) ^ 2 *
        (inner ℝ ((S n).rightBasis ((S n).natIndex (h_length n) (m - 1)) : H) fTrue) ^ 2) +
      (inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) (m - 1)) : F) noise) ^ 2 := by
  let j := (S n).natIndex (h_length n) (m - 1)
  let u : H := ((S n).rightBasis j : H)
  let v : F := ((S n).leftBasis j : F)
  let s := (S n).singularValue j
  let a := inner ℝ v (K n fTrue)
  let ξ := inner ℝ v noise
  let e := K n (FilterRegularization.estimationError (Rtsvd n (m - 1)) (K n) fTrue noise)
  have hs : s ≠ 0 := (S n).singularValue_pos j |>.ne'
  have hstep (g : F) : Rtsvd n m g = Rtsvd n (m - 1) g +
      ((1 / s) * inner ℝ v g) • u := by
    exact tsvdReconstructionStep_apply h_tsvd n hm g
  have hprev (g : F) : inner ℝ u (Rtsvd n (m - 1) g) = 0 :=
    inner_stepMode_reconstructionPrev_eq_zero h_tsvd n hm g
  have hinner : inner ℝ v e = -a := by
    dsimp [e]
    rw [FilterRegularization.estimationError_def, map_sub, inner_sub_right]
    change inner ℝ ((S n).leftBasis j : F)
      (K n (Rtsvd n (m - 1) (K n fTrue + noise))) - a = -a
    rw [← ContinuousLinearMap.adjoint_inner_left, (S n).adjoint_map_left,
      real_inner_smul_left]
    change s * inner ℝ u (Rtsvd n (m - 1) (K n fTrue + noise)) - a = -a
    rw [hprev]
    ring
  have herror : FilterRegularization.estimationError (Rtsvd n m) (K n) fTrue noise =
      FilterRegularization.estimationError (Rtsvd n (m - 1)) (K n) fTrue noise +
        ((1 / s) * inner ℝ v (K n fTrue + noise)) • u := by
    rw [FilterRegularization.estimationError_def, hstep,
      FilterRegularization.estimationError_def]
    abel
  have hcurr : K n (FilterRegularization.estimationError (Rtsvd n m) (K n) fTrue noise) =
      e + (a + ξ) • v := by
    rw [herror, map_add, map_smul]
    have hKu : K n u = s • v := (S n).map_right j
    rw [hKu, smul_smul]
    have hscalar : ((1 / s) * inner ℝ v (K n fTrue + noise)) * s = a + ξ := by
      dsimp [a, ξ]
      rw [inner_add_right]
      field_simp [hs]
    rw [hscalar]
  have hinner' : inner ℝ e v = -a := by rw [real_inner_comm]; exact hinner
  have hvnorm : ‖v‖ = 1 := by
    simpa [v] using (S n).leftBasis.orthonormal.norm_eq_one j
  change ‖K n (FilterRegularization.estimationError (Rtsvd n m) (K n) fTrue noise)‖ ^ 2 -
    ‖e‖ ^ 2 = -(s ^ 2 * (inner ℝ u fTrue) ^ 2) + ξ ^ 2
  have hsignal : a ^ 2 = s ^ 2 * (inner ℝ u fTrue) ^ 2 :=
    predictiveRisk_signalCoefficient_sq K S fTrue n j
  rw [← hsignal]
  rw [hcurr, norm_add_sq_real, inner_smul_right, hinner',
    norm_smul, hvnorm, mul_one, Real.norm_eq_abs, sq_abs]
  ring

include h_tsvd in
/-- For square-integrable noise at data size `n`, adding singular mode `m - 1`
changes the expected predictive risk by the difference between that mode's noise
second moment and squared left singular coefficient of `K n fTrue`, divided by `n`. -/
theorem predictiveRisk_backwardStep_eq_modeSecondMoment
    {n m : ℕ} (hm : 0 < m) (h_noise_memLp : MemLp (η n) 2 μ) {τ : ℝ}
    (h_variance : ∫ ω,
      (inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) (m - 1)) : F) (η n ω)) ^ 2 ∂μ = τ) :
    expectedPredictiveRiskObjective μ K Rtsvd fTrue η n m -
      expectedPredictiveRiskObjective μ K Rtsvd fTrue η n (m - 1) =
    (τ - (inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) (m - 1)) : F)
      (K n fTrue)) ^ 2) / (n : ℝ) := by
  let j := (S n).natIndex (h_length n) (m - 1)
  let v : F := ((S n).leftBasis j : F)
  have hLp (k : ℕ) : MemLp (fun ω ↦
      FilterRegularization.estimationError (Rtsvd n k) (K n) fTrue (η n ω)) 2 μ := by
    have hconst : MemLp (fun _ : Ω ↦ Rtsvd n k (K n fTrue) - fTrue) 2 μ := memLp_const _
    convert hconst.add (h_noise_memLp.continuousLinearMap_comp (Rtsvd n k)) using 1
    funext ω
    simp [FilterRegularization.estimationError_def, map_add, sub_eq_add_neg,
      add_comm, add_left_comm]
  have hi (k : ℕ) : Integrable (fun ω ↦
      ‖K n (FilterRegularization.estimationError (Rtsvd n k) (K n) fTrue (η n ω))‖ ^ 2) μ :=
    ((hLp k).continuousLinearMap_comp (K n)).integrable_norm_pow (by decide)
  have hnoise : Integrable (fun ω ↦ (inner ℝ v (η n ω)) ^ 2) μ :=
    (MemLp.const_inner v h_noise_memLp).integrable_sq
  have hpw : (fun ω ↦
      ‖K n (FilterRegularization.estimationError (Rtsvd n m) (K n) fTrue (η n ω))‖ ^ 2 -
        ‖K n (FilterRegularization.estimationError (Rtsvd n (m - 1)) (K n) fTrue (η n ω))‖ ^ 2) =
      fun ω ↦ (inner ℝ v (η n ω)) ^ 2 - (inner ℝ v (K n fTrue)) ^ 2 := by
    funext ω
    rw [predictiveRiskStep_pointwise K S h_length fTrue Rtsvd h_tsvd hm (η n ω)]
    change -((S n).singularValue j ^ 2 * (inner ℝ ((S n).rightBasis j : H) fTrue) ^ 2) +
      (inner ℝ v (η n ω)) ^ 2 = (inner ℝ v (η n ω)) ^ 2 - (inner ℝ v (K n fTrue)) ^ 2
    rw [show (inner ℝ v (K n fTrue)) ^ 2 =
      (S n).singularValue j ^ 2 * (inner ℝ ((S n).rightBasis j : H) fTrue) ^ 2 from
      predictiveRisk_signalCoefficient_sq K S fTrue n j]
    ring
  rw [expectedPredictiveRiskObjective_apply, expectedPredictiveRiskObjective_apply,
    integral_div, integral_div, ← sub_div, ← integral_sub (hi m) (hi (m - 1)), hpw,
    integral_sub hnoise (integrable_const _)]
  simp only [v, j, h_variance, integral_const, probReal_univ, one_smul]

include h_tsvd in
private lemma predictiveRisk_backwardStep_eq_of_decay
    {n m : ℕ} (hm : 0 < m) (h_noise_memLp : MemLp (η n) 2 μ)
    (h_singularDecay : (S n).HasAlgebraicSingularValueSquareDecay (h_length n) c p)
    (h_fourierDecay : (S n).HasAlgebraicFourierCoefficientSquareDecay (h_length n) fTrue b q)
    {τ : ℝ}
    (h_variance : ∫ ω,
      (inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) (m - 1)) : F) (η n ω)) ^ 2 ∂μ = τ) :
    expectedPredictiveRiskObjective μ K Rtsvd fTrue η n m -
      expectedPredictiveRiskObjective μ K Rtsvd fTrue η n (m - 1) =
    (τ - b * c * (m : ℝ) ^ (-(p + q))) / (n : ℝ) := by
  let j := (S n).natIndex (h_length n) (m - 1)
  let v : F := ((S n).leftBasis j : F)
  have hsignal : (inner ℝ v (K n fTrue)) ^ 2 = b * c * (m : ℝ) ^ (-(p + q)) := by
    have hs : (S n).singularValue j ^ 2 = c * (m : ℝ) ^ (-p) := by
      have h := h_singularDecay ⟨m, hm⟩
      have hseq := (S n).singularValueSequence_apply (h_length n) ⟨m, hm⟩
      rw [hseq] at h
      simpa only [j, PNat.natPred_eq_pred, Nat.pred_eq_sub_one, PNat.mk_coe] using h
    have hf : (inner ℝ ((S n).rightBasis j : H) fTrue) ^ 2 = b * (m : ℝ) ^ (-q) := by
      have h := h_fourierDecay ⟨m, hm⟩
      have hseq := (S n).generalizedFourierCoefficientSequence_apply (h_length n) fTrue ⟨m, hm⟩
      rw [hseq] at h
      simpa only [j, PNat.natPred_eq_pred, Nat.pred_eq_sub_one, PNat.mk_coe] using h
    change (inner ℝ ((S n).leftBasis j : F) (K n fTrue)) ^ 2 = _
    rw [predictiveRisk_signalCoefficient_sq K S fTrue n j]
    rw [hs, hf, show -(p + q) = -p + -q by ring,
      Real.rpow_add (by positivity : (0 : ℝ) < m)]
    ring
  rw [predictiveRisk_backwardStep_eq_modeSecondMoment
    μ K S h_length fTrue η Rtsvd h_tsvd hm h_noise_memLp h_variance]
  change (τ - (inner ℝ v (K n fTrue)) ^ 2) / (n : ℝ) = _
  rw [hsignal]

include h_tsvd in
/-- With exact algebraic square decay of the singular values and Fourier
coefficients and square-integrable noise at positive data size `n`, adding
mode `m - 1` changes the expected predictive risk by
`σ ^ 2 / n ^ 2 - (b * c / n) * m ^ (-(p + q))` when that mode's noise second
moment is `σ ^ 2 / n`. -/
theorem predictiveRisk_backwardStep_eq_of_modeVariance
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (h_noise_memLp : MemLp (η n) 2 μ)
    (h_singularDecay : (S n).HasAlgebraicSingularValueSquareDecay (h_length n) c p)
    (h_fourierDecay : (S n).HasAlgebraicFourierCoefficientSquareDecay (h_length n) fTrue b q)
    (h_variance : ∫ ω,
      (inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) (m - 1)) : F) (η n ω)) ^ 2 ∂μ =
        σ ^ 2 / (n : ℝ)) :
    expectedPredictiveRiskObjective μ K Rtsvd fTrue η n m -
      expectedPredictiveRiskObjective μ K Rtsvd fTrue η n (m - 1) =
    σ ^ 2 / (n : ℝ) ^ 2 - (b * c) / (n : ℝ) * (m : ℝ) ^ (-(p + q)) := by
  rw [predictiveRisk_backwardStep_eq_of_decay μ K S h_length fTrue b c p q η Rtsvd h_tsvd
    hm h_noise_memLp h_singularDecay h_fourierDecay h_variance]
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  field_simp [hn_ne]

variable (h_noise_memLp : ∀ n, MemLp (η n) 2 μ)
variable (h_singularDecay :
  ∀ n, (S n).HasAlgebraicSingularValueSquareDecay (h_length n) c p)
variable (h_fourierDecay :
  ∀ n, (S n).HasAlgebraicFourierCoefficientSquareDecay (h_length n) fTrue b q)

include h_noise_memLp h_singularDecay h_fourierDecay h_tsvd in
/-- Under exact algebraic square decay of the singular values and Fourier
coefficients, the predictive-risk increment at a positive cutoff `m` is
`(τ - b * c * m ^ (-(p + q))) / n` for square-integrable noise with second
moment `τ` in the newly included left singular mode. -/
theorem expectedPredictiveRiskObjective_backwardStep_eq_of_modeSecondMoment
    {n m : ℕ} (hm : 0 < m) {τ : ℝ}
    (h_variance : ∫ ω,
      (inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) (m - 1)) : F) (η n ω)) ^ 2 ∂μ = τ) :
    expectedPredictiveRiskObjective μ K Rtsvd fTrue η n m -
      expectedPredictiveRiskObjective μ K Rtsvd fTrue η n (m - 1) =
    (τ - b * c * (m : ℝ) ^ (-(p + q))) / (n : ℝ) :=
  predictiveRisk_backwardStep_eq_of_decay μ K S h_length fTrue b c p q η Rtsvd h_tsvd
    hm (h_noise_memLp n) (h_singularDecay n) (h_fourierDecay n) h_variance

variable (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q) (h_σ : 0 < σ)
/- The normalized noise second moment is prescribed only in the `n`
observed modes. -/
variable (h_noise_modeVariance : ∀ n i, i < n → ∫ ω,
  (inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) i) : F) (η n ω)) ^ 2 ∂μ =
    σ ^ 2 / (n : ℝ))

include h_b h_c h_p h_q h_σ h_noise_memLp h_noise_modeVariance
  h_singularDecay h_fourierDecay h_tsvd

omit h_p h_q h_σ in
/-- With exact algebraic square decay, positive amplitudes `b` and `c`, and
square-integrable noise with second moment `σ² / n` in the observed modes,
the admissible cutoff `1` eventually has smaller expected predictive risk than
`0`, since `σ² / n < b * c` for all sufficiently large `n`. -/
theorem predictiveRisk_lowerEndpoint_not_minimizer_eventually :
    ∀ᶠ n in atTop, ¬ IsMinOn (expectedPredictiveRiskObjective μ K Rtsvd fTrue η n) (𝒵(n)) 0 := by
  have hthr : ∀ᶠ n : ℕ in atTop, σ ^ 2 / (b * c) < (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (σ ^ 2 / (b * c)))
  filter_upwards [hthr, eventually_ge_atTop (1 : ℕ)] with n hn hn1
  intro hmin
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hn1
  have hstep := expectedPredictiveRiskObjective_backwardStep_eq_of_modeSecondMoment
    μ K S h_length fTrue b c p q η Rtsvd h_tsvd h_noise_memLp
    h_singularDecay h_fourierDecay (n := n) (m := 1) (by decide)
    (by simpa using h_noise_modeVariance n 0 (by omega))
  simp only [Nat.cast_one, Real.one_rpow, mul_one] at hstep
  have hquot : σ ^ 2 / (n : ℝ) < b * c := by
    rw [div_lt_iff₀ hnreal]
    simpa only [mul_comm] using (div_lt_iff₀ (mul_pos h_b h_c)).1 hn
  have hneg : (σ ^ 2 / (n : ℝ) - b * c) / (n : ℝ) < 0 :=
    div_neg_of_neg_of_pos (sub_neg.2 hquot) hnreal
  have hone : 1 ∈ 𝒵(n) := ⟨Nat.zero_le _, hn1⟩
  have hle := (isMinOn_iff.1 hmin) 1 hone
  simp only [Nat.sub_self] at hstep
  linarith

omit h_b h_c in
/-- With exact algebraic square decay with `1 < p` and `1 < q` and square-integrable
noise with second moment `σ² / n` in the observed modes for `0 < σ`, the
admissible cutoff `n - 1` eventually has smaller expected predictive risk than
`n`: the last-mode signal term decays faster than its noise second moment. -/
theorem predictiveRisk_upperEndpoint_not_minimizer_eventually :
    ∀ᶠ n in atTop, ¬ IsMinOn (expectedPredictiveRiskObjective μ K Rtsvd fTrue η n) (𝒵(n)) n := by
  have hpq : 0 < p + q - 1 := by linarith
  have hlim : Tendsto (fun n : ℕ ↦ b * c * (n : ℝ) ^ (-(p + q - 1))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hpq).comp tendsto_natCast_atTop_atTop).const_mul (b * c)
  have hsmall : ∀ᶠ n : ℕ in atTop,
      b * c * (n : ℝ) ^ (-(p + q - 1)) < σ ^ 2 :=
    hlim.eventually (gt_mem_nhds (pow_pos h_σ 2))
  filter_upwards [hsmall, eventually_ge_atTop (1 : ℕ)] with n hn hn1
  intro hmin
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hn1
  have hsplit : (n : ℝ) ^ (-(p + q - 1)) = (n : ℝ) ^ (-(p + q)) * n := by
    convert Real.rpow_add_one hnreal.ne' (-(p + q)) using 1
    congr 1
    ring
  rw [hsplit] at hn
  have hquot : b * c * (n : ℝ) ^ (-(p + q)) < σ ^ 2 / (n : ℝ) := by
    rw [lt_div_iff₀ hnreal]
    nlinarith
  have hpos : 0 < (σ ^ 2 / (n : ℝ) - b * c * (n : ℝ) ^ (-(p + q))) / (n : ℝ) :=
    div_pos (sub_pos.2 hquot) hnreal
  have hstep := expectedPredictiveRiskObjective_backwardStep_eq_of_modeSecondMoment
    μ K S h_length fTrue b c p q η Rtsvd h_tsvd h_noise_memLp
    h_singularDecay h_fourierDecay (m := n) hn1
    (h_noise_modeVariance n (n - 1) (by omega))
  have hprev : n - 1 ∈ 𝒵(n) := ⟨Nat.zero_le _, Nat.sub_le _ _⟩
  have hle := (isMinOn_iff.1 hmin) (n - 1) hprev
  linarith

/-- With positive decay amplitudes `b` and `c`, exact algebraic square decay
with `1 < p` and `1 < q`, and square-integrable noise with observed-mode second
moments `σ² / n` for `0 < σ`, neither endpoint of `𝒵(n)` minimizes expected
predictive risk for all sufficiently large data sizes `n`. -/
theorem predictiveRisk_endpoints_not_minimizers_eventually :
    ∀ᶠ n in atTop,
      ¬ IsMinOn (expectedPredictiveRiskObjective μ K Rtsvd fTrue η n) (𝒵(n)) 0 ∧
        ¬ IsMinOn (expectedPredictiveRiskObjective μ K Rtsvd fTrue η n) (𝒵(n)) n := by
  exact (predictiveRisk_lowerEndpoint_not_minimizer_eventually
    (μ := μ) (K := K) (S := S) (h_length := h_length) (fTrue := fTrue)
    (b := b) (c := c) (p := p) (q := q) (σ := σ) (η := η) (Rtsvd := Rtsvd)
    (h_tsvd := h_tsvd) (h_noise_memLp := h_noise_memLp)
    (h_singularDecay := h_singularDecay) (h_fourierDecay := h_fourierDecay)
    (h_b := h_b) (h_c := h_c) (h_noise_modeVariance := h_noise_modeVariance)).and
      (predictiveRisk_upperEndpoint_not_minimizer_eventually
        (μ := μ) (K := K) (S := S) (h_length := h_length) (fTrue := fTrue)
        (b := b) (c := c) (p := p) (q := q) (σ := σ) (η := η) (Rtsvd := Rtsvd)
        (h_tsvd := h_tsvd) (h_noise_memLp := h_noise_memLp)
        (h_singularDecay := h_singularDecay) (h_fourierDecay := h_fourierDecay)
        (h_p := h_p) (h_q := h_q) (h_σ := h_σ)
        (h_noise_modeVariance := h_noise_modeVariance))


end

/-- At positive sample size and cutoff and for nonzero `c`, the scalar predictive-risk
increment is the estimation-error increment scaled by `(c / n) * m ^ (-p)`.
For positive `c` the multiplier is positive, so the increments have the same sign. -/
theorem predictiveStep_eq_mul_estimationStep {b c p q σ : ℝ}
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (hc : c ≠ 0) :
    σ ^ 2 / (n : ℝ) ^ 2 - (b * c) / (n : ℝ) * (m : ℝ) ^ (-(p + q)) =
      ((c / (n : ℝ)) * (m : ℝ) ^ (-p)) *
        (-b * (m : ℝ) ^ (-q) + (σ ^ 2 / (n : ℝ)) * (1 / c) * (m : ℝ) ^ p) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hsplit : (m : ℝ) ^ (-(p + q)) = (m : ℝ) ^ (-p) * (m : ℝ) ^ (-q) := by
    rw [show -(p + q) = -p + -q by ring, Real.rpow_add hm0]
  have hcancel : (m : ℝ) ^ (-p) * (m : ℝ) ^ p = 1 := by
    rw [← Real.rpow_add hm0, neg_add_cancel, Real.rpow_zero]
  have hnoise :
      ((c / (n : ℝ)) * (m : ℝ) ^ (-p)) *
        ((σ ^ 2 / (n : ℝ)) * (1 / c) * (m : ℝ) ^ p) = σ ^ 2 / (n : ℝ) ^ 2 := by
    calc
      _ = (σ ^ 2 / (n : ℝ) ^ 2) * (c * (1 / c)) * ((m : ℝ) ^ (-p) * (m : ℝ) ^ p) := by
        field_simp [hc, hn0]
      _ = _ := by simp [hc, hcancel, div_eq_mul_inv]
  rw [mul_add, hnoise, hsplit]
  ring

/-- The scalar predictive-risk increment is nondecreasing on positive cutoffs
when the signal amplitude product and the exponent sum are nonnegative. -/
theorem predictiveStep_mono {b c p q σ : ℝ} {n j₁ j₂ : ℕ}
    (h1 : 0 < j₁) (h12 : j₁ ≤ j₂) (hbc : 0 ≤ b * c) (hpq : 0 ≤ p + q) :
    σ ^ 2 / (n : ℝ) ^ 2 - (b * c) / (n : ℝ) * (j₁ : ℝ) ^ (-(p + q)) ≤
      σ ^ 2 / (n : ℝ) ^ 2 - (b * c) / (n : ℝ) * (j₂ : ℝ) ^ (-(p + q)) := by
  have hj1 : (0 : ℝ) < (j₁ : ℝ) := by exact_mod_cast h1
  have hj12 : (j₁ : ℝ) ≤ (j₂ : ℝ) := by exact_mod_cast h12
  have hdecay := Real.rpow_le_rpow_of_nonpos hj1 hj12 (neg_nonpos.mpr hpq)
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left hdecay (div_nonneg hbc (Nat.cast_nonneg n))) _

/-- At the sample-size cutoff, the scalar predictive-risk increment is eventually
positive for positive `b, c, σ` and `p, q > 1`. The decaying signal term is bounded
by `b * c / n ^ 3`, which is smaller than `σ ^ 2 / n ^ 2` once `n > b * c / σ ^ 2`. -/
theorem predictiveStep_diagonal_pos_eventually {b c p q σ : ℝ}
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q) (h_σ : 0 < σ) :
    ∀ᶠ n : ℕ in atTop,
      0 < σ ^ 2 / (n : ℝ) ^ 2 - (b * c) / (n : ℝ) * (n : ℝ) ^ (-(p + q)) := by
  have hthr : ∀ᶠ n : ℕ in atTop, (b * c) / σ ^ 2 < (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop ((b * c) / σ ^ 2))
  filter_upwards [hthr, eventually_ge_atTop (2 : ℕ)] with n hn hn2
  have hn2' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1 : (1 : ℝ) < (n : ℝ) := by linarith
  have hσ2 : 0 < σ ^ 2 := pow_pos h_σ 2
  have hle : (n : ℝ) ^ (-(p + q)) ≤ (n : ℝ) ^ (-2 : ℝ) :=
    (Real.rpow_le_rpow_left_iff hn1).2 (by linarith)
  have hterm : (b * c) / (n : ℝ) * (n : ℝ) ^ (-2 : ℝ) = (b * c) / (n : ℝ) ^ 3 := by
    rw [Real.rpow_neg hn0.le, Real.rpow_two]
    field_simp
  apply sub_pos.mpr
  calc
    _ ≤ (b * c) / (n : ℝ) * (n : ℝ) ^ (-2 : ℝ) :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    _ = (b * c) / (n : ℝ) ^ 3 := hterm
    _ < σ ^ 2 / (n : ℝ) ^ 2 := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ 3)]
      have hcancel : σ ^ 2 / (n : ℝ) ^ 2 * (n : ℝ) ^ 3 = σ ^ 2 * (n : ℝ) := by
        field_simp
      rw [hcancel, mul_comm (σ ^ 2)]
      exact (div_lt_iff₀ hσ2).1 hn

section PredictiveRiskMinimizers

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

section Endpoints

variable (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q) (h_σ : 0 < σ)
variable (h_noise_memLp : ∀ n, MemLp (η n) 2 μ)
variable (h_noise_modeVariance : ∀ n i, i < n → ∫ ω,
  (inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) i) : F) (η n ω)) ^ 2 ∂μ =
    σ ^ 2 / (n : ℝ))
variable (h_singularDecay :
  ∀ n, (S n).HasAlgebraicSingularValueSquareDecay (h_length n) c p)
variable (h_fourierDecay :
  ∀ n, (S n).HasAlgebraicFourierCoefficientSquareDecay (h_length n) fTrue b q)
variable (h_tsvd : IsTsvdReconstructionFamily K S h_length Rtsvd)

include h_b h_c h_noise_memLp h_noise_modeVariance h_singularDecay h_fourierDecay h_tsvd in
/-- Under exact algebraic square decay with positive amplitudes and square-integrable
noise with observed-mode second moment `σ ^ 2 / n`, cutoff `1` eventually has smaller
expected predictive risk than cutoff `0`. -/
theorem predictiveRisk_one_lt_zero_eventually :
    ∀ᶠ n : ℕ in atTop,
      expectedPredictiveRiskObjective μ K Rtsvd fTrue η n 1 <
        expectedPredictiveRiskObjective μ K Rtsvd fTrue η n 0 := by
  have hthr : ∀ᶠ n : ℕ in atTop, σ ^ 2 / (b * c) < (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (σ ^ 2 / (b * c)))
  filter_upwards [hthr, eventually_ge_atTop (1 : ℕ)] with n hn hn1
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hstep := predictiveRisk_backwardStep_eq_of_modeVariance
    μ K S h_length fTrue b c p q σ η Rtsvd h_tsvd (m := 1) hn1 (by decide)
    (h_noise_memLp n) (h_singularDecay n) (h_fourierDecay n)
    (h_noise_modeVariance n 0 hn1)
  simp only [Nat.sub_self, Nat.cast_one, Real.one_rpow, mul_one] at hstep
  -- The sample-size threshold makes the first difference negative.
  have hquot : σ ^ 2 / (n : ℝ) < b * c := by
    rw [div_lt_iff₀ hn0]
    simpa only [mul_comm] using (div_lt_iff₀ (mul_pos h_b h_c)).1 hn
  have hfactor : σ ^ 2 / (n : ℝ) ^ 2 - (b * c) / (n : ℝ) =
      (σ ^ 2 / (n : ℝ) - b * c) / (n : ℝ) := by
    field_simp
  apply sub_neg.mp
  rw [hstep, hfactor]
  exact div_neg_of_neg_of_pos (sub_neg.mpr hquot) hn0

include h_b h_c h_p h_q h_σ h_noise_memLp h_noise_modeVariance
  h_singularDecay h_fourierDecay h_tsvd in
/-- Under exact algebraic square decay with positive amplitudes and `p, q > 1`,
and square-integrable noise with observed-mode second moment `σ ^ 2 / n` for
positive `σ`, cutoff `n - 1` eventually has smaller predictive risk than cutoff `n`. -/
theorem predictiveRisk_pred_lt_self_eventually :
    ∀ᶠ n : ℕ in atTop,
      expectedPredictiveRiskObjective μ K Rtsvd fTrue η n (n - 1) <
        expectedPredictiveRiskObjective μ K Rtsvd fTrue η n n := by
  filter_upwards [predictiveStep_diagonal_pos_eventually h_b h_c h_p h_q h_σ,
    eventually_ge_atTop (1 : ℕ)] with n hpos hn
  have hstep := predictiveRisk_backwardStep_eq_of_modeVariance
    μ K S h_length fTrue b c p q σ η Rtsvd h_tsvd (m := n) hn hn
    (h_noise_memLp n) (h_singularDecay n) (h_fourierDecay n)
    (h_noise_modeVariance n (n - 1) (by omega))
  exact sub_pos.mp (hstep.symm ▸ hpos)

end Endpoints

/-- If the scalar predictive-risk increment is positive at the positive sample
size `n`, then the predictive risk at `n` is no greater than at any cutoff
`m ≥ n`. This uses exact algebraic square decay with nonnegative `b * c` and
`p + q`, and the noise second-moment law in every mode at sample size `n`. -/
theorem predictiveRisk_le_of_diagonalStep_pos
    (h_tsvd : IsTsvdReconstructionFamily K S h_length Rtsvd)
    {n : ℕ} (hn : 0 < n) (hbc : 0 ≤ b * c) (hpq : 0 ≤ p + q)
    (h_noise_memLp : MemLp (η n) 2 μ)
    (h_singularDecay : (S n).HasAlgebraicSingularValueSquareDecay (h_length n) c p)
    (h_fourierDecay : (S n).HasAlgebraicFourierCoefficientSquareDecay (h_length n) fTrue b q)
    (h_noise_modeVariance : ∀ i, ∫ ω,
      (inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) i) : F) (η n ω)) ^ 2 ∂μ =
        σ ^ 2 / (n : ℝ))
    (hstep : 0 < σ ^ 2 / (n : ℝ) ^ 2 - (b * c) / (n : ℝ) * (n : ℝ) ^ (-(p + q)))
    {m : ℕ} (hmn : n ≤ m) :
    expectedPredictiveRiskObjective μ K Rtsvd fTrue η n n ≤
      expectedPredictiveRiskObjective μ K Rtsvd fTrue η n m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction k with
  | zero => simp
  | succ k ih =>
      have hpred : n + k + 1 - 1 = n + k := by omega
      have hstepn := predictiveRisk_backwardStep_eq_of_modeVariance
        μ K S h_length fTrue b c p q σ η Rtsvd h_tsvd (m := n + k + 1) hn (by omega)
        h_noise_memLp h_singularDecay h_fourierDecay (h_noise_modeVariance _)
      rw [hpred] at hstepn
      have hpos := lt_of_lt_of_le hstep
        (predictiveStep_mono (j₂ := n + k + 1) hn (by omega) hbc hpq)
      exact ih.trans (sub_pos.mp (hstepn.symm ▸ hpos)).le

variable (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q) (h_σ : 0 < σ)
variable (h_noise_memLp : ∀ n, MeasureTheory.MemLp (η n) 2 μ)
variable (h_noise_meanZero : ∀ n, ∫ ω, η n ω ∂μ = 0)
variable
  (h_noise_modeVariance :
    ∀ n i,
      ∫ ω,
        (inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) i) : F) (η n ω)) ^ 2 ∂μ =
          σ ^ 2 / (n : ℝ))
variable (h_singularDecay :
  ∀ n, (S n).HasAlgebraicSingularValueSquareDecay (h_length n) c p)
variable (h_fourierDecay :
  ∀ n, (S n).HasAlgebraicFourierCoefficientSquareDecay (h_length n) fTrue b q)
variable (h_tsvd : IsTsvdReconstructionFamily K S h_length Rtsvd)

include h_b h_c h_p h_q h_σ h_noise_memLp h_noise_meanZero h_noise_modeVariance
  h_singularDecay h_fourierDecay h_tsvd

/-- For TSVD with positive amplitudes and noise scale, exact algebraic square decay
with `p, q > 1`, and square-integrable mean-zero noise with second moments
`σ ^ 2 / n` in all modes, an interior minimizer of expected predictive risk on
the admissible interval lies
between the floor of the real balance point minus one and the floor itself.
The two one-step signs give weak bounds, allowing ties. -/
theorem predictiveRisk_interiorMinimizer_window
    {n mStar : ℕ} (hn : 0 < n)
    (hmin :
      IsMinOn (expectedPredictiveRiskObjective μ K Rtsvd fTrue η n)
        (admissibleIndexSet n) mStar)
    (hm_pos : 0 < mStar) (hm_lt : mStar < n) :
    optimalIndex b c p q σ n - 1 ≤ mStar ∧ mStar ≤ optimalIndex b c p q σ n := by
  have hpq : 0 < p + q := by linarith
  have hmin_icc :
      IsMinOn (expectedPredictiveRiskObjective μ K Rtsvd fTrue η n) (Set.Icc 0 n) mStar := hmin
  -- The two one-step signs at the interior minimizer.
  have hback := IsMinOn.backwardDiff_nonpos _ n mStar hmin_icc hm_lt
  have hfwd := IsMinOn.fwdDiff_nonneg _ n mStar hmin_icc hm_lt
  rw [fwdDiff] at hfwd
  have hbackeq := predictiveRisk_backwardStep_eq_of_modeVariance
    μ K S h_length fTrue b c p q σ η Rtsvd h_tsvd (m := mStar) hn hm_pos
    (h_noise_memLp n) (h_singularDecay n) (h_fourierDecay n)
    (h_noise_modeVariance n (mStar - 1))
  have hpred : mStar + 1 - 1 = mStar := by omega
  have hfwdeq := predictiveRisk_backwardStep_eq_of_modeVariance
    μ K S h_length fTrue b c p q σ η Rtsvd h_tsvd (m := mStar + 1) hn (Nat.succ_pos _)
    (h_noise_memLp n) (h_singularDecay n) (h_fourierDecay n)
    (by simpa only [hpred] using h_noise_modeVariance n mStar)
  rw [hpred] at hfwdeq
  rw [hbackeq, predictiveStep_eq_mul_estimationStep hn hm_pos h_c.ne'] at hback
  rw [hfwdeq, predictiveStep_eq_mul_estimationStep hn (Nat.succ_pos _) h_c.ne'] at hfwd
  -- The positive factors transfer the predictive-risk signs to estimation-error signs.
  have hstep_back := nonpos_of_mul_nonpos_right hback (by positivity)
  have hstep_fwd := nonneg_of_mul_nonneg_right hfwd (by positivity)
  -- Convert the two signs into bounds by the real balance point.
  have hupper := le_benchmark_of_stepExpr_nonpos h_b h_c hpq h_σ
    (x := (mStar : ℝ)) (by exact_mod_cast hm_pos) hn hstep_back
  have hlower := benchmark_le_of_stepExpr_nonneg h_b h_c hpq h_σ
    (x := ((mStar + 1 : ℕ) : ℝ)) (by positivity) hn hstep_fwd
  have hprofile := balancePoint_eq_optimalIndexProfile b c p q σ hn h_b h_c
  rw [hprofile] at hupper hlower
  have hprofile_nonneg : 0 ≤ optimalIndexProfile b c p q σ n := by
    rw [optimalIndexProfile_def]
    positivity
  rw [optimalIndex_def, ← optimalIndexProfile_def]
  constructor
  · -- The lower benchmark bound gives the natural floor minus one.
    have hfloor_le := Nat.floor_le_of_le hlower
    omega
  · -- The upper benchmark bound puts the cutoff below the floor.
    exact (Nat.le_floor_iff hprofile_nonneg).2 hupper

/-- For TSVD with positive amplitudes and noise scale, exact algebraic square decay
with `p, q > 1`, and square-integrable mean-zero noise with second moments
`σ ^ 2 / n` in all modes, any family minimizing predictive risk on the
admissible intervals eventually lies strictly between `0` and `n`. -/
theorem predictiveRisk_minimizer_interior_eventually
    {mP : ℕ → ℕ}
    (hmin :
      ∀ n,
        IsMinOn (expectedPredictiveRiskObjective μ K Rtsvd fTrue η n) (admissibleIndexSet n) (mP n)) :
    ∀ᶠ n in atTop, 0 < mP n ∧ mP n < n := by
  have h_observed := fun (n i : ℕ) (_ : i < n) ↦ h_noise_modeVariance n i
  filter_upwards [
    predictiveRisk_one_lt_zero_eventually μ K S h_length fTrue b c p q σ η Rtsvd
      h_b h_c h_noise_memLp h_observed h_singularDecay h_fourierDecay h_tsvd,
    predictiveRisk_pred_lt_self_eventually μ K S h_length fTrue b c p q σ η Rtsvd
      h_b h_c h_p h_q h_σ h_noise_memLp h_observed h_singularDecay h_fourierDecay h_tsvd,
    predictiveStep_diagonal_pos_eventually h_b h_c h_p h_q h_σ,
    eventually_ge_atTop (1 : ℕ)] with n hone hpred hpos hn
  have hlow := isMinOn_iff.1 (hmin n)
  constructor
  · by_contra hnot
    have hzero : mP n = 0 := Nat.eq_zero_of_not_pos hnot
    have hle := hlow 1 ⟨Nat.zero_le _, hn⟩
    rw [hzero] at hle
    exact (not_lt_of_ge hle) hone
  · by_contra hnot
    have htail := predictiveRisk_le_of_diagonalStep_pos μ K S h_length fTrue b c p q σ η Rtsvd
      h_tsvd hn (mul_pos h_b h_c).le (by linarith) (h_noise_memLp n)
      (h_singularDecay n) (h_fourierDecay n) (h_noise_modeVariance n) hpos (Nat.le_of_not_lt hnot)
    have hle := hlow (n - 1) ⟨Nat.zero_le _, Nat.sub_le _ _⟩
    exact (not_lt_of_ge (htail.trans hle)) hpred

end PredictiveRiskMinimizers

end TsvdEstimation

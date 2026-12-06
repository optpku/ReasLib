/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, ReasBook Team, Yifan Bai, Wanli Ma, Zichen Wang
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import ReasLib.Analysis.InverseProblems.EstimationError
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Order.Filter.Extr
public import ReasLib.Analysis.InverseProblems.SingularFourierDecay
public import ReasLib.Analysis.InverseProblems.SingularValueDecay
public import ReasLib.Analysis.InverseProblems.TSVD.EstimationObjective
public import ReasLib.Analysis.InverseProblems.TSVD.Reconstruction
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
      simpa [j] using h_singularDecay ⟨m, hm⟩
    have hf : (inner ℝ ((S n).rightBasis j : H) fTrue) ^ 2 = b * (m : ℝ) ^ (-q) := by
      simpa [j] using h_fourierDecay ⟨m, hm⟩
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


end TsvdEstimation

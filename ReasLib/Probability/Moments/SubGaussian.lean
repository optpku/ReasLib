/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
Source: https://github.com/YuanheZ/lean-stat-learning-theory
-/

module

public import Mathlib.Probability.Moments.SubGaussian
public import ReasLib.MeasureTheory.Function.Integrable

import ReasLib.Probability.Moments.MGF
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Topology.Order.OrderClosed

/-!
# Scalar sub-Gaussian MGF scales

Real variance proxies and positive admissible scales give sub-Gaussian moment-generating
function certificates. The infimum of the admissible scales defines the scalar ψ₂ scale,
and finite vectors also have a maximum coordinate scale.
-/

public section

open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology

noncomputable section

/-- A real random variable is sub-Gaussian with real variance proxy `σ_sq` when
the proxy is nonnegative, every exponential tilt is integrable, and the MGF
is bounded by the Gaussian MGF with that proxy. -/
@[expose] def IsSubGaussian {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (σ_sq : ℝ)
    (μ : Measure Ω) : Prop :=
  ∃ h : 0 ≤ σ_sq, HasSubgaussianMGF X ⟨σ_sq, h⟩ μ

/-- A sub-Gaussian MGF certificate at proxy `c` also gives a certificate at any
larger proxy `d`. -/
lemma hasSubgaussianMGF_mono_param {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {c d : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) (hcd : (c : ℝ) ≤ d) :
    HasSubgaussianMGF X d μ where
  integrable_exp_mul t := h.integrable_exp_mul t
  mgf_le t := by
    have hmul : (c : ℝ) * t ^ 2 ≤ (d : ℝ) * t ^ 2 :=
      mul_le_mul_of_nonneg_right hcd (sq_nonneg t)
    calc
      mgf X μ t ≤ exp ((c : ℝ) * t ^ 2 / 2) := h.mgf_le t
      _ ≤ exp ((d : ℝ) * t ^ 2 / 2) := exp_le_exp.mpr (by linarith)

/-- Under a finite measure, the right tail of a sub-Gaussian variable at a nonnegative
threshold `t` is bounded by `exp (-t^2 / (2 * σ_sq))`. -/
lemma IsSubGaussian.measure_ge_le {α : Type*} [MeasurableSpace α]
  {X : α → ℝ} {σ_sq : ℝ} {μ : Measure α} [IsFiniteMeasure μ]
  (h_sg : IsSubGaussian X σ_sq μ) (t : ℝ) (ht : 0 ≤ t) :
  μ.real {x | t ≤ X x} ≤ Real.exp (-t^2 / (2 * σ_sq)) := by
  rcases h_sg with ⟨hσ_sq, hX⟩
  convert hX.measure_ge_le ht using 2
  change -t ^ 2 / (2 * σ_sq) = -t ^ 2 / (2 * σ_sq)
  rfl

/-- Monotonicity of the sub-Gaussian property with respect to the variance proxy. -/
lemma IsSubGaussian.mono {α : Type*} [MeasurableSpace α]
  {X : α → ℝ} {σ_sq σ_sq' : ℝ} {μ : MeasureTheory.Measure α}
  (h : IsSubGaussian X σ_sq μ) (hle : σ_sq ≤ σ_sq') :
  IsSubGaussian X σ_sq' μ := by
  obtain ⟨hσ, hX⟩ := h
  exact ⟨hσ.trans hle, hasSubgaussianMGF_mono_param hX hle⟩

/-- A scale `K` is admissible for `X` if it is strictly positive and `X` has
a sub-Gaussian MGF certificate with variance proxy `K²`. This MGF convention
gives a scale equivalent up to universal constants to the Orlicz ψ₂ norm for
centered variables under probability laws. -/
@[expose] def HasSubGaussianPsi2Bound {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ)
    (μ : Measure Ω) (K : ℝ) : Prop :=
  0 < K ∧ HasSubgaussianMGF X ⟨K ^ 2, sq_nonneg K⟩ μ

/-- The ψ₂ sub-Gaussian scale as the infimum of admissible MGF scales. -/
@[expose] def subGaussianPsi2Norm {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ)
    (μ : Measure Ω) : ℝ :=
  sInf {K : ℝ | HasSubGaussianPsi2Bound X μ K}

/-- Finiteness of the ψ₂ scale: there is at least one admissible MGF scale. -/
@[expose] def HasFiniteSubGaussianPsi2Norm {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ)
    (μ : Measure Ω) : Prop :=
  ∃ K : ℝ, HasSubGaussianPsi2Bound X μ K

/-- The infimum of admissible MGF scales is nonnegative when one exists. -/
lemma subGaussianPsi2Norm_nonneg {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ}
    {μ : Measure Ω} (hfin : HasFiniteSubGaussianPsi2Norm X μ) :
    0 ≤ subGaussianPsi2Norm X μ := by
  exact le_csInf hfin fun K hK => hK.1.le

/-- If admissible MGF scales exist, every strict upper bound on their infimum
lies above an admissible scale. -/
private lemma exists_hasSubGaussianPsi2Bound_lt {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {μ : Measure Ω} {R : ℝ}
    (hfin : HasFiniteSubGaussianPsi2Norm X μ)
    (hR : subGaussianPsi2Norm X μ < R) :
    ∃ K : ℝ, HasSubGaussianPsi2Bound X μ K ∧ K < R := by
  let S : Set ℝ := {K : ℝ | HasSubGaussianPsi2Bound X μ K}
  have hne : S.Nonempty := hfin
  by_contra h
  push Not at h
  have hR_le : R ≤ sInf S := le_csInf hne fun K hK => h K hK
  exact not_lt_of_ge hR_le (by simpa [subGaussianPsi2Norm, S] using hR)

/-- A scale strictly above the infimum of a nonempty set of admissible scales
gives an MGF certificate with variance proxy equal to its square. -/
lemma hasSubgaussianMGF_of_subGaussianPsi2Norm_lt {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {μ : Measure Ω} {R : ℝ}
    (hfin : HasFiniteSubGaussianPsi2Norm X μ)
    (hR : subGaussianPsi2Norm X μ < R) :
    HasSubgaussianMGF X ⟨R ^ 2, sq_nonneg R⟩ μ := by
  obtain ⟨K, hK, hKR⟩ := exists_hasSubGaussianPsi2Bound_lt hfin hR
  have hRpos : 0 < R := lt_trans hK.1 hKR
  have hsq : K ^ 2 ≤ R ^ 2 :=
    (sq_le_sq₀ hK.1.le hRpos.le).2 hKR.le
  exact hasSubgaussianMGF_mono_param hK.2 (by
    change K ^ 2 ≤ R ^ 2
    exact hsq)

/-- Any scale at or above the infimum of a nonempty set of admissible scales
gives an MGF certificate with variance proxy equal to its square. -/
lemma hasSubgaussianMGF_of_subGaussianPsi2Norm_le {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {μ : Measure Ω} {R : ℝ}
    (hfin : HasFiniteSubGaussianPsi2Norm X μ) (hR : subGaussianPsi2Norm X μ ≤ R) :
    HasSubgaussianMGF X ⟨R ^ 2, sq_nonneg R⟩ μ where
  integrable_exp_mul t := by
    have hnorm_nonneg : 0 ≤ subGaussianPsi2Norm X μ :=
      subGaussianPsi2Norm_nonneg hfin
    have hlt : subGaussianPsi2Norm X μ < R + 1 := by linarith
    exact (hasSubgaussianMGF_of_subGaussianPsi2Norm_lt hfin hlt).integrable_exp_mul t
  mgf_le t := by
    have hlim_const :
        Tendsto (fun _ : ℝ => mgf X μ t) (𝓝[>] (0 : ℝ)) (𝓝 (mgf X μ t)) :=
      tendsto_const_nhds
    have hlim_bound :
        Tendsto
          (fun ε : ℝ =>
            exp ((((⟨(R + ε) ^ 2, sq_nonneg (R + ε)⟩ : ℝ≥0) : ℝ) * t ^ 2) / 2))
          (𝓝[>] (0 : ℝ))
          (𝓝 (exp ((((⟨R ^ 2, sq_nonneg R⟩ : ℝ≥0) : ℝ) * t ^ 2) / 2))) := by
      have hcont :
          ContinuousAt (fun ε : ℝ => exp (((R + ε) ^ 2) * t ^ 2 / 2)) 0 := by
        fun_prop
      simpa only [NNReal.coe_mk, add_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hev :
        (fun _ : ℝ => mgf X μ t) ≤ᶠ[𝓝[>] (0 : ℝ)]
          fun ε =>
            exp ((((⟨(R + ε) ^ 2, sq_nonneg (R + ε)⟩ : ℝ≥0) : ℝ) * t ^ 2) / 2) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hεpos : 0 < ε := by simpa using hε
      have hlt : subGaussianPsi2Norm X μ < R + ε := by linarith
      exact (hasSubgaussianMGF_of_subGaussianPsi2Norm_lt hfin hlt).mgf_le t
    exact le_of_tendsto_of_tendsto hlim_const hlim_bound hev

/-- If admissible MGF scales exist and their infimum is positive, the infimum
is itself admissible. -/
lemma hasSubGaussianPsi2Bound_subGaussianPsi2Norm_of_pos {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {μ : Measure Ω} (hfin : HasFiniteSubGaussianPsi2Norm X μ)
    (hpos : 0 < subGaussianPsi2Norm X μ) :
    HasSubGaussianPsi2Bound X μ (subGaussianPsi2Norm X μ) :=
  ⟨hpos, hasSubgaussianMGF_of_subGaussianPsi2Norm_le hfin le_rfl⟩

namespace ProbabilityTheory

/-- Maximum MGF-ψ₂ scale of a finite scalar random family, with value zero for an
empty index type. -/
@[expose] def maxFamilySubGaussianPsi2Norm {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (X : ι → Ω → ℝ) (μ : Measure Ω) : ℝ := by
  classical
  exact if h : (Finset.univ : Finset ι).Nonempty then
    (Finset.univ : Finset ι).sup' h fun i => subGaussianPsi2Norm (X i) μ
  else 0

/-- Each member's scalar MGF-ψ₂ scale is at most the maximum over the finite family. -/
lemma subGaussianPsi2Norm_le_maxFamilySubGaussianPsi2Norm {ι Ω : Type*}
    [Fintype ι] [MeasurableSpace Ω] (X : ι → Ω → ℝ) (μ : Measure Ω) (i : ι) :
    subGaussianPsi2Norm (X i) μ ≤ maxFamilySubGaussianPsi2Norm X μ := by
  classical
  unfold maxFamilySubGaussianPsi2Norm
  rw [dite_eq_left (show (Finset.univ : Finset ι).Nonempty from ⟨i, Finset.mem_univ i⟩)]
  exact Finset.le_sup' (f := fun i => subGaussianPsi2Norm (X i) μ) (Finset.mem_univ i)

end ProbabilityTheory

/-- Maximum coordinate ψ₂ scale for a finite random vector. It is `0` for the
empty index type. -/
@[expose] def maxSubGaussianPsi2Norm {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (X : Fin n → Ω → ℝ) (μ : Measure Ω) : ℝ :=
  maxFamilySubGaussianPsi2Norm X μ

/-- Each coordinate MGF scale is at most the maximum coordinate scale. -/
lemma subGaussianPsi2Norm_le_maxSubGaussianPsi2Norm {Ω : Type*}
    [MeasurableSpace Ω] {n : ℕ} {X : Fin n → Ω → ℝ} {μ : Measure Ω}
    (i : Fin n) :
    subGaussianPsi2Norm (X i) μ ≤ maxSubGaussianPsi2Norm X μ :=
  subGaussianPsi2Norm_le_maxFamilySubGaussianPsi2Norm X μ i

/-- A sub-Gaussian random variable has integrable exponential tilts. -/
lemma IsSubGaussian.integrable_exp_mul {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {σ_sq : ℝ} {μ : Measure Ω} [IsFiniteMeasure μ]
    (h_sg : IsSubGaussian X σ_sq μ) (t : ℝ) :
    Integrable (fun x => Real.exp (t * X x)) μ := by
  obtain ⟨_, h_mgf⟩ := h_sg
  exact h_mgf.integrable_exp_mul t

/-- A sub-Gaussian real random variable is integrable. -/
lemma IsSubGaussian.integrable {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {σ_sq : ℝ} {μ : Measure Ω} [IsFiniteMeasure μ]
    (h_sg : IsSubGaussian X σ_sq μ) :
    Integrable X μ := by
  obtain ⟨_, h_mgf⟩ := h_sg
  exact h_mgf.integrable

/-- A finite supremum of a sub-Gaussian family is integrable. -/
lemma integrable_ciSup_of_fintype_subGaussian {Ω : Type*} [MeasurableSpace Ω]
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {Y : ι → Ω → ℝ} {σ_sq : ι → ℝ} {μ : Measure Ω} [IsFiniteMeasure μ]
    (h_sg : ∀ i, IsSubGaussian (Y i) (σ_sq i) μ) :
    Integrable (fun x => ⨆ i, Y i x) μ :=
  integrable_ciSup_of_fintype (fun i => (h_sg i).integrable)

/-- A finite supremum of absolute values of a sub-Gaussian family is integrable. -/
lemma integrable_ciSup_abs_of_fintype_subGaussian {Ω : Type*} [MeasurableSpace Ω]
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {Y : ι → Ω → ℝ} {σ_sq : ι → ℝ} {μ : Measure Ω} [IsFiniteMeasure μ]
    (h_sg : ∀ i, IsSubGaussian (Y i) (σ_sq i) μ) :
    Integrable (fun x => ⨆ i, |Y i x|) μ :=
  integrable_ciSup_abs_of_fintype (fun i => (h_sg i).integrable)

/-- Under a probability law, a real variable vanishes almost surely if all
strictly positive and strictly negative exponential tilts are integrable and
the MGF is bounded by `1` at every real tilt. -/
lemma ae_eq_zero_of_mgf_le_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ}
    (hY_mgf : ∀ l : ℝ, μ[fun ω => exp (l * Y ω)] ≤ 1)
    (hY_int_exp_pos : ∀ l : ℝ, 0 < l → Integrable (fun ω => exp (l * Y ω)) μ)
    (hY_int_exp_neg : ∀ l : ℝ, l < 0 → Integrable (fun ω => exp (l * Y ω)) μ) :
    Y =ᵐ[μ] (fun _ => 0) := by
  have hY : HasSubgaussianMGF Y 0 μ := by
    constructor
    · intro l
      rcases lt_trichotomy l 0 with hl | rfl | hl
      · exact hY_int_exp_neg l hl
      · simpa only [zero_mul, exp_zero] using (integrable_const (μ := μ) (1 : ℝ))
      · exact hY_int_exp_pos l hl
    · intro l
      simpa only [mgf, NNReal.coe_zero, zero_mul, zero_div, exp_zero] using hY_mgf l
  exact hY.ae_eq_zero_of_hasSubgaussianMGF_zero

end

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Under a probability measure, an MGF certificate with variance proxy `σ²` for
a positive scale `σ` gives the absolute tail bound `2 exp (-u² / (2 σ²))` at
every positive threshold `u`. -/
lemma HasSubgaussianMGF.measure_abs_ge_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {σ u : ℝ} (hσ : 0 < σ)
    (hX : HasSubgaussianMGF X ⟨σ ^ 2, sq_nonneg σ⟩ μ) (hu : 0 < u) :
    (μ {ω | u ≤ |X ω|}).toReal ≤ 2 * exp (-u ^ 2 / (2 * σ ^ 2)) := by
  change HasSubgaussianMGF X ⟨σ ^ 2, pow_nonneg hσ.le 2⟩ μ at hX
  have h_subset : {ω | u ≤ |X ω|} ⊆ {ω | u ≤ X ω} ∪ {ω | u ≤ -X ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rcases le_or_gt 0 (X ω) with hω_nonneg | hω_neg
    · left
      simpa [abs_of_nonneg hω_nonneg] using hω
    · right
      simpa [abs_of_neg hω_neg] using hω
  calc
    μ.real {ω | u ≤ |X ω|}
        ≤ μ.real ({ω | u ≤ X ω} ∪ {ω | u ≤ -X ω}) :=
      measureReal_mono h_subset (measure_ne_top μ _)
    _ ≤ μ.real {ω | u ≤ X ω} + μ.real {ω | u ≤ -X ω} :=
      measureReal_union_le _ _
    _ ≤ exp (-u ^ 2 / (2 * σ ^ 2)) + exp (-u ^ 2 / (2 * σ ^ 2)) :=
      add_le_add (hX.measure_ge_le hu.le) (hX.neg.measure_ge_le hu.le)
    _ = 2 * exp (-u ^ 2 / (2 * σ ^ 2)) := (two_mul _).symm

private lemma hasSubgaussianMGF_integral_le_zero {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {c : ℝ≥0} (h : HasSubgaussianMGF X c μ) :
    ∫ ω, X ω ∂μ ≤ 0 := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set t : ℝ := ε / ((c : ℝ) + 1) with ht_def
  have hden_pos : 0 < (c : ℝ) + 1 := by positivity
  have ht_pos : 0 < t := by
    rw [ht_def]
    positivity
  have hmean := ProbabilityTheory.mean_le_log_mgf h.integrable ht_pos (h.integrable_exp_mul t)
  have hmgf_pos : 0 < mgf X μ t := mgf_pos (h.integrable_exp_mul t)
  have hlog_le : log (mgf X μ t) ≤ (c : ℝ) * t ^ 2 / 2 := by
    calc
      log (mgf X μ t) ≤ log (exp ((c : ℝ) * t ^ 2 / 2)) :=
        log_le_log hmgf_pos (h.mgf_le t)
      _ = (c : ℝ) * t ^ 2 / 2 := log_exp _
  have hmean_le : ∫ ω, X ω ∂μ ≤ (1 / t) * ((c : ℝ) * t ^ 2 / 2) :=
    hmean.trans (mul_le_mul_of_nonneg_left hlog_le (by positivity))
  calc
    ∫ ω, X ω ∂μ ≤ (1 / t) * ((c : ℝ) * t ^ 2 / 2) := hmean_le
    _ = (c : ℝ) * t / 2 := by field_simp [ht_pos.ne']
    _ ≤ ε := by
      rw [ht_def]
      have hratio : (c : ℝ) / ((c : ℝ) + 1) ≤ 1 :=
        (div_le_one hden_pos).mpr (by linarith)
      calc
        (c : ℝ) * (ε / ((c : ℝ) + 1)) / 2 =
            (ε / 2) * ((c : ℝ) / ((c : ℝ) + 1)) := by ring
        _ ≤ (ε / 2) * 1 := mul_le_mul_of_nonneg_left hratio (by positivity)
        _ ≤ ε := by linarith
    _ = 0 + ε := by ring

/-- A random variable satisfying the global sub-Gaussian MGF bound is centered. -/
lemma HasSubgaussianMGF.integral_eq_zero {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {c : ℝ≥0} (h : HasSubgaussianMGF X c μ) :
    ∫ ω, X ω ∂μ = 0 := by
  have hle : ∫ ω, X ω ∂μ ≤ 0 := hasSubgaussianMGF_integral_le_zero h
  have hle_neg : ∫ ω, -X ω ∂μ ≤ 0 := hasSubgaussianMGF_integral_le_zero h.neg
  have hge : 0 ≤ ∫ ω, X ω ∂μ := by
    rw [integral_neg] at hle_neg
    linarith
  exact le_antisymm hle hge

/-- A finite weighted sum of independent sub-Gaussian variables is sub-Gaussian with
variance proxy given by the sum of the individual proxies times the squared weights. -/
lemma HasSubgaussianMGF.sum_const_mul_of_iIndepFun {ι : Type*} {μ : Measure Ω}
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) {c : ι → ℝ≥0}
    {s : Finset ι} (h_subG : ∀ i ∈ s, HasSubgaussianMGF (X i) (c i) μ)
    (a : ι → ℝ) :
    HasSubgaussianMGF (fun ω => ∑ i ∈ s, a i * X i ω)
      (∑ i ∈ s, Real.toNNReal (a i ^ 2) * c i) μ := by
  have h_indep_mul :
      iIndepFun (fun i => fun ω => a i * X i ω) μ := by
    simpa [Function.comp_def] using
      h_indep.comp (fun i x => a i * x) (fun i => by fun_prop)
  have h_subG_mul :
      ∀ i ∈ s, HasSubgaussianMGF (fun ω => a i * X i ω)
      (Real.toNNReal (a i ^ 2) * c i) μ := by
    intro i hi
    convert (h_subG i hi).const_mul (a i) using 1
    rw [Real.toNNReal_of_nonneg (sq_nonneg (a i))]
    congr 1
  exact HasSubgaussianMGF.sum_of_iIndepFun h_indep_mul h_subG_mul

end ProbabilityTheory

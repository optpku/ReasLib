/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.Probability.Martingale.Convergence
public import ReasLib.MeasureTheory.Function.LpConvergence
public import ReasLib.MeasureTheory.Integral.SeriesConvergence
public import ReasLib.Probability.Process.Filtration
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.Probability.Martingale.BorelCantelli
import Mathlib.Tactic.TFAE
import ReasLib.Analysis.Convex.Abs
import ReasLib.MeasureTheory.Function.UniformIntegrable
import ReasLib.Probability.Martingale.Basic
import ReasLib.MeasureTheory.Integral.Scheffe

/-!
# Discrete-time martingale convergence

A real submartingale with bounded positive-part expectations and a nonnegative
supermartingale each converge almost surely to an integrable limit. Under uniform
integrability, the module gives conditional expectation comparisons with these limits
and extensions to a terminal time at infinity. For nonnegative martingales, preservation
of expectation in the limit characterizes uniform integrability. A one-step drift bound
with summable errors gives almost-sure convergence and summability of the decrements.

For `p > 1`, a martingale bounded in `Lᵖ` converges almost surely and in `Lᵖ` to its
canonical limit. If the pathwise supremum of the absolute increments is integrable,
almost-sure finite convergence is characterized pathwise by boundedness above or below.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 11.
-/

open Filter ProbabilityTheory
open scoped ENNReal MeasureTheory ProbabilityTheory Topology

namespace MeasureTheory

open Filtration

universe u

section

variable {Ω : Type u} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
variable {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ} {p : ℝ}
variable [IsProbabilityMeasure μ]

/-- For a real-valued discrete-time martingale on a probability space whose `L^p` seminorms
are uniformly bounded for `p > 1`, the absolute `p`-th powers form a uniformly integrable
family in `L¹`. Conditional Jensen bounds these powers by the conditional expectations of
the integrable absolute `p`-th power of the canonical limit. -/
public theorem Martingale.uniformIntegrable_abs_rpow_of_lp_bounded
    (hf : Martingale X ℱ μ) (hp : 1 < p)
    (hbounded : ∃ C : NNReal, ∀ n, eLpNorm (X n) (ENNReal.ofReal p) μ ≤ C) :
    UniformIntegrable (fun n ω ↦ |X n ω| ^ p) 1 μ := by
  let L : Ω → ℝ := ℱ.limitProcess X μ
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨C, hC⟩ := hbounded
  have hmem_X : ∀ n, MemLp (X n) (ENNReal.ofReal p) μ := fun n ↦
    (hC n).trans_lt ENNReal.coe_lt_top
  have hUI_l1 : UniformIntegrable X 1 μ :=
    uniformIntegrable_of_bounded_memLp_family_of_one_lt μ hp hmem_X ⟨C, hC⟩
  have hmem_limit : MemLp L (ENNReal.ofReal p) μ :=
    hf.submartingale.memLp_limitProcess hC
  have hcondEq (n : ℕ) : X n =ᵐ[μ] μ[L | ℱ n] :=
    hf.ae_eq_condExp_limitProcess hUI_l1 n
  have hpowIntegrable : Integrable (fun ω ↦ |L ω| ^ p) μ := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le] using
      hmem_limit.integrable_norm_rpow
        (by simp [ENNReal.ofReal_eq_zero, not_le_of_gt hp0]) ENNReal.ofReal_ne_top
  let condPow : ℕ → Ω → ℝ := fun n ↦ μ[fun ω ↦ |L ω| ^ p | ℱ n]
  have hcondPowUI : UniformIntegrable condPow 1 μ :=
    hpowIntegrable.uniformIntegrable_condExp_filtration (f := ℱ)
  have hcont : Continuous (fun x : ℝ ↦ |x| ^ p) :=
    continuous_abs.rpow_const fun _ ↦ Or.inr hp0.le
  refine hcondPowUI.of_ae_norm_le
    (fun n ↦ hcont.comp_aestronglyMeasurable (hmem_X n).aestronglyMeasurable) ?_
  intro n
  have hjensen : ∀ᵐ ω ∂μ, |μ[L | ℱ n] ω| ^ p ≤ condPow n ω :=
    (Real.convexOn_abs_rpow p hp.le).map_condExp_le_of_finiteDimensional (ℱ.le n)
      (hmem_limit.integrable (ENNReal.one_le_ofReal.mpr hp.le)) hpowIntegrable
  refine ⟨n, ?_⟩
  filter_upwards [hcondEq n, hjensen] with ω hω hle
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), hω]
  exact hle.trans (Real.le_norm_self _)

/-- A real-valued discrete-time martingale on a probability space with uniformly bounded
`L^p` seminorms for `p > 1` converges almost surely and in `L^p` to its canonical limit.
The limit belongs to `L^p` and is strongly measurable for the supremum of the filtration. -/
public theorem martingale_convergence_to_memLp_limitProcess_of_lp_bounded
    (hf : Martingale X ℱ μ) (hp : 1 < p)
    (hbounded : ∃ C : NNReal, ∀ n, eLpNorm (X n) (ENNReal.ofReal p) μ ≤ C) :
    StronglyMeasurable[⨆ n, ℱ n] (ℱ.limitProcess X μ) ∧
      MemLp (ℱ.limitProcess X μ) (ENNReal.ofReal p) μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n ↦ X n ω) atTop (𝓝 (ℱ.limitProcess X μ ω))) ∧
      @TendstoInLp Ω m0 ℝ _ (ENNReal.ofReal p) ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
        μ X (ℱ.limitProcess X μ) := by
  have hp1 : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp.le
  obtain ⟨C, hC⟩ := hbounded
  have hmem_X : ∀ n, MemLp (X n) (ENNReal.ofReal p) μ := fun n ↦
    (hC n).trans_lt ENNReal.coe_lt_top
  have hmem_limit := hf.submartingale.memLp_limitProcess hC
  have hUI_l1 : UniformIntegrable X 1 μ :=
    uniformIntegrable_of_bounded_memLp_family_of_one_lt μ hp hmem_X ⟨C, hC⟩
  have hlimit_ae := hf.submartingale.ae_tendsto_limitProcess_of_uniformIntegrable hUI_l1
  have hpower : UniformIntegrable (fun n ω ↦ ‖X n ω‖ ^ p) 1 μ := by
    simpa only [Real.norm_eq_abs] using hf.uniformIntegrable_abs_rpow_of_lp_bounded hp ⟨C, hC⟩
  have hUI := hpower.of_norm_rpow (zero_lt_one.trans hp) (fun n ↦ (hmem_X n).aestronglyMeasurable)
  have hnorm := tendsto_Lp_finite_of_tendsto_ae hp1 ENNReal.ofReal_ne_top
    hUI.aestronglyMeasurable hmem_limit hUI.unifIntegrable hlimit_ae
  exact ⟨stronglyMeasurable_limitProcess, hmem_limit, hlimit_ae,
    (@tendstoInLp_iff_tendsto_eLpNorm Ω m0 ℝ _ (ENNReal.ofReal p) ⟨hp1⟩ μ X
      (ℱ.limitProcess X μ)).2 ⟨hmem_X, hmem_limit, hnorm⟩⟩

/-- A real-valued discrete-time martingale on a probability space with uniformly bounded
`L^p` seminorms for `p > 1` converges in `L^p` to its canonical limit process. -/
public theorem Martingale.tendstoInLp_limitProcess_of_lp_bounded
    (hf : Martingale X ℱ μ) (hp : 1 < p)
    (hbounded : ∃ C : NNReal, ∀ n, eLpNorm (X n) (ENNReal.ofReal p) μ ≤ C) :
    @TendstoInLp Ω m0 ℝ _ (ENNReal.ofReal p) ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
      μ X (ℱ.limitProcess X μ) :=
  (martingale_convergence_to_memLp_limitProcess_of_lp_bounded hf hp hbounded).2.2.2

/-- For a real-valued discrete-time martingale on a probability space whose `L^p` seminorms
are uniformly bounded for `p > 1`, the `L^p` seminorm of the difference from its canonical
limit process tends to zero. -/
public theorem martingale_tendsto_eLpNorm_limitProcess_of_lp_bounded
    (hf : Martingale X ℱ μ) (hp : 1 < p)
    (hbounded : ∃ C : NNReal, ∀ n, eLpNorm (X n) (ENNReal.ofReal p) μ ≤ C) :
    Tendsto (fun n ↦ eLpNorm (X n - ℱ.limitProcess X μ) (ENNReal.ofReal p) μ) atTop (𝓝 0) :=
  @TendstoInLp.tendsto_eLpNorm Ω m0 ℝ _ (ENNReal.ofReal p) ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
    μ X (ℱ.limitProcess X μ) (hf.tendstoInLp_limitProcess_of_lp_bounded hp hbounded)

end

variable {Ω : Type u} [MeasurableSpace Ω]
variable {ℱ : Filtration ℕ ‹MeasurableSpace Ω›} {μ : Measure Ω}
variable {X : ℕ → Ω → ℝ}

/-- Pointwise negation preserves uniform integrability in `L¹`. -/
private theorem uniformIntegrable_neg
    (hUI : UniformIntegrable X 1 μ) :
    UniformIntegrable (-X) 1 μ := by
  rcases hUI with ⟨hX_unif, C, hC⟩
  refine ⟨hX_unif.neg, C, fun n ↦ ?_⟩
  simpa only [Pi.neg_apply, eLpNorm_neg] using hC n

/-- The negated limit process of the negated sequence is strongly measurable with
respect to the supremum of the filtration. -/
public theorem Filtration.stronglyMeasurable_neg_limitProcess :
    StronglyMeasurable[⨆ n, ℱ n] (fun ω ↦ -(ℱ.limitProcess (-X) μ ω)) := by
  have h_limit : StronglyMeasurable[⨆ n, ℱ n] (ℱ.limitProcess (-X) μ) :=
    stronglyMeasurable_limitProcess
  change StronglyMeasurable[⨆ n, ℱ n] (-(ℱ.limitProcess (-X) μ))
  exact h_limit.neg

variable [IsFiniteMeasure μ]

/-- For a real-valued discrete-time martingale that is uniformly integrable in `L¹` on a finite
measure space, the integral of the canonical limit equals the integral at every time. -/
public theorem Martingale.integral_limitProcess_eq_of_uniformIntegrable
    (hX : Martingale X ℱ μ) (hUI : UniformIntegrable X 1 μ) (n : ℕ) :
    μ[ℱ.limitProcess X μ] = μ[X n] := by
  calc
    μ[ℱ.limitProcess X μ] = ∫ ω, (μ[ℱ.limitProcess X μ | ℱ n]) ω ∂μ :=
      (integral_condExp (ℱ.le n)).symm
    _ = μ[X n] := integral_congr_ae (hX.ae_eq_condExp_limitProcess hUI n).symm

/-- For a pointwise nonnegative real-valued discrete-time martingale on a finite measure space,
the expectation of its canonical almost-sure limit equals the initial expectation if and only if
the martingale is uniformly integrable in `L¹`.

Constant martingale expectations give a uniform `L¹` bound and hence almost-sure convergence.
When the limit preserves expectation, Scheffé's theorem gives `L¹` convergence and thus uniform
integrability. Conversely, integrating the conditional-expectation identity at time zero
recovers the initial expectation. -/
public theorem nonnegative_martingale_limitProcess_expectation_eq_iff_uniformIntegrable
    {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ ‹MeasurableSpace Ω›} {X : ℕ → Ω → ℝ}
    (hX : Martingale X ℱ μ) (hX_nonneg : 0 ≤ X) :
    μ[ℱ.limitProcess X μ] = μ[X 0] ↔ UniformIntegrable X 1 μ := by
  let Xlim : Ω → ℝ := ℱ.limitProcess X μ
  constructor
  · intro h_limit_expectation
    have h_expectation_eq : ∀ n, μ[X n] = μ[X 0] := by
      intro n
      exact (martingale_expectation_eq hX (Nat.zero_le n)).symm
    let R : NNReal := Real.toNNReal (μ[X 0])
    have h_bound : ∀ n, eLpNorm (X n) 1 μ ≤ (R : ENNReal) := by
      intro n
      calc
        eLpNorm (X n) 1 μ = ENNReal.ofReal (∫ ω, ‖X n ω‖ ∂μ) := by
          rw [eLpNorm_one_eq_lintegral_enorm (hX.integrable n).aestronglyMeasurable]
          exact (ofReal_integral_norm_eq_lintegral_enorm (hX.integrable n)).symm
        _ = ENNReal.ofReal (μ[X n]) := by
          refine congrArg ENNReal.ofReal ?_
          refine integral_congr_ae ?_
          filter_upwards [Filter.Eventually.of_forall fun ω ↦ hX_nonneg n ω] with ω hω
          rw [Real.norm_eq_abs, abs_of_nonneg hω]
        _ = ENNReal.ofReal (μ[X 0]) := by rw [h_expectation_eq n]
        _ ≤ (R : ENNReal) := le_rfl
    have h_tendsto_ae :
        ∀ᵐ ω ∂μ, Tendsto (fun n ↦ X n ω) atTop (𝓝 (Xlim ω)) :=
      hX.submartingale.ae_tendsto_limitProcess h_bound
    have h_nonneg_ae : ∀ n, 0 ≤ᵐ[μ] X n := fun n ↦ .of_forall (hX_nonneg n)
    have h_expectation_const : Tendsto (fun n ↦ μ[X n]) atTop (𝓝 (μ[X 0])) := by
      have h_eq :
          (fun n ↦ μ[X n]) = fun _ : ℕ ↦ μ[X 0] := by
        funext n
        rw [h_expectation_eq n]
      simp [h_eq]
    obtain ⟨h_limit_integrable, h_tendsto_integral_norm⟩ :=
      scheffe_of_nonnegative_ae_tendsto
        (fun n ↦ hX.integrable n) h_nonneg_ae h_tendsto_ae h_expectation_const
    have h_tendsto_integral_norm_zero :
        Tendsto (fun n ↦ ∫ ω, ‖X n ω - Xlim ω‖ ∂μ) atTop (𝓝 0) := by
      simpa [Xlim, h_limit_expectation] using h_tendsto_integral_norm
    have h_tendsto_eLpNorm :
        Tendsto (fun n ↦ eLpNorm (X n - Xlim) 1 μ) atTop (𝓝 0) := by
      have h_ofReal :
          Tendsto
            (fun n ↦ ENNReal.ofReal (∫ ω, ‖X n ω - Xlim ω‖ ∂μ))
            atTop (𝓝 (ENNReal.ofReal 0)) :=
        (ENNReal.continuous_ofReal.tendsto 0).comp h_tendsto_integral_norm_zero
      have h_eq :
          (fun n ↦ eLpNorm (X n - Xlim) 1 μ) =
            fun n ↦ ENNReal.ofReal (∫ ω, ‖X n ω - Xlim ω‖ ∂μ) := by
        funext n
        have h_sub_integrable := (hX.integrable n).sub h_limit_integrable
        rw [eLpNorm_one_eq_lintegral_enorm h_sub_integrable.aestronglyMeasurable]
        exact (ofReal_integral_norm_eq_lintegral_enorm h_sub_integrable).symm
      simpa [h_eq] using h_ofReal
    refine ⟨?_, R, h_bound⟩
    exact unifIntegrable_of_tendsto_Lp le_rfl (by simp)
      (fun n ↦ memLp_one_iff_integrable.mpr (hX.integrable n))
      (memLp_one_iff_integrable.mpr h_limit_integrable) h_tendsto_eLpNorm
  · exact fun hUI ↦ hX.integral_limitProcess_eq_of_uniformIntegrable hUI 0

/-- On a finite measure space, a pointwise nonnegative supermartingale has an integrable
signed limit `ω ↦ -(ℱ.limitProcess (-X) μ ω)` and converges to it almost everywhere. -/
public theorem Supermartingale.integrable_limitProcess_and_ae_tendsto_of_nonneg
    (hX : Supermartingale X ℱ μ) (hX_nonneg : 0 ≤ X) :
    Integrable (fun ω ↦ -(ℱ.limitProcess (-X) μ ω)) μ ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n ↦ X n ω) atTop (𝓝 (-(ℱ.limitProcess (-X) μ ω))) := by
  let R : NNReal := Real.toNNReal (μ[X 0])
  have hbound : ∀ n, eLpNorm (-X n) 1 μ ≤ R := by
    intro n
    have hexpect : μ[X n] ≤ μ[X 0] := by
      simpa only [setIntegral_univ] using
        hX.setIntegral_le (Nat.zero_le n) MeasurableSet.univ
    calc
      eLpNorm (-X n) 1 μ = ENNReal.ofReal (∫ ω, ‖-X n ω‖ ∂μ) := by
        rw [eLpNorm_one_eq_lintegral_enorm (hX.integrable n).neg.aestronglyMeasurable]
        simpa only [Pi.neg_apply] using
          (ofReal_integral_norm_eq_lintegral_enorm (hX.integrable n).neg).symm
      _ = ENNReal.ofReal (μ[X n]) := by
        congr 1
        apply integral_congr_ae
        exact .of_forall fun ω ↦ by
          simp only [norm_neg, Real.norm_eq_abs, abs_of_nonneg (hX_nonneg n ω)]
      _ ≤ ENNReal.ofReal (μ[X 0]) := ENNReal.ofReal_le_ofReal hexpect
      _ = (R : ENNReal) := rfl
  refine ⟨((hX.neg.memLp_limitProcess hbound).integrable le_rfl).neg, ?_⟩
  filter_upwards [hX.neg.ae_tendsto_limitProcess hbound] with ω hω
  simpa using hω.neg

/-- On a finite measure space, the signed limit `ω ↦ -(ℱ.limitProcess (-X) μ ω)` of a
pointwise nonnegative real-valued discrete-time supermartingale is strongly measurable
for the supremum of the filtration, and the supermartingale converges to it almost surely. -/
public theorem Supermartingale.stronglyMeasurable_limitProcess_and_ae_tendsto_of_nonneg
    (hX : Supermartingale X ℱ μ) (hX_nonneg : 0 ≤ X) :
    StronglyMeasurable[⨆ n, ℱ n] (fun ω ↦ -(ℱ.limitProcess (-X) μ ω)) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n ↦ X n ω) atTop (𝓝 (-(ℱ.limitProcess (-X) μ ω))) :=
  ⟨Filtration.stronglyMeasurable_neg_limitProcess,
    (hX.integrable_limitProcess_and_ae_tendsto_of_nonneg hX_nonneg).2⟩

/-- On a finite measure space, the signed limit `ω ↦ -(ℱ.limitProcess (-X) μ ω)` of a
pointwise nonnegative real-valued discrete-time supermartingale is nonnegative almost surely,
by closedness of the nonnegative half-line. -/
public theorem Supermartingale.ae_nonneg_limitProcess_of_nonneg
    (hX : Supermartingale X ℱ μ) (hX_nonneg : 0 ≤ X) :
    0 ≤ᵐ[μ] (fun ω ↦ -(ℱ.limitProcess (-X) μ ω)) :=
  (hX.integrable_limitProcess_and_ae_tendsto_of_nonneg hX_nonneg).2.mono fun ω hω ↦
    isClosed_Ici.mem_of_tendsto hω (Eventually.of_forall fun n ↦ hX_nonneg n ω)

/-- On a finite measure space, the expectation of the signed limit
`ω ↦ -(ℱ.limitProcess (-X) μ ω)` of a pointwise nonnegative real-valued discrete-time
supermartingale is bounded by its initial expectation. -/
public theorem Supermartingale.integral_limitProcess_le_of_nonneg
    (hX : Supermartingale X ℱ μ) (hX_nonneg : 0 ≤ X) :
    μ[fun ω ↦ -(ℱ.limitProcess (-X) μ ω)] ≤ μ[X 0] := by
  obtain ⟨hlimit_int, hlimit_tendsto⟩ := hX.integrable_limitProcess_and_ae_tendsto_of_nonneg hX_nonneg
  have hlimit_nonneg := hX.ae_nonneg_limitProcess_of_nonneg hX_nonneg
  -- Fatou bounds the integral of the signed limit by the liminf of the time-slice integrals.
  have hfatou :
      ∫⁻ ω, ENNReal.ofReal (-(ℱ.limitProcess (-X) μ ω)) ∂μ ≤
        liminf (fun n ↦ ∫⁻ ω, ENNReal.ofReal (X n ω) ∂μ) atTop := by
    have hliminf_eq :
        (fun ω ↦ liminf (fun n ↦ ENNReal.ofReal (X n ω)) atTop) =ᵐ[μ]
          fun ω ↦ ENNReal.ofReal (-(ℱ.limitProcess (-X) μ ω)) := by
      filter_upwards [hlimit_tendsto] with ω hω
      have hω' :
          Tendsto (fun n ↦ ENNReal.ofReal (X n ω)) atTop
            (𝓝 (ENNReal.ofReal (-(ℱ.limitProcess (-X) μ ω)))) :=
        (ENNReal.continuous_ofReal.tendsto (-(ℱ.limitProcess (-X) μ ω))).comp hω
      exact hω'.liminf_eq
    calc
      ∫⁻ ω, ENNReal.ofReal (-(ℱ.limitProcess (-X) μ ω)) ∂μ =
          ∫⁻ ω, liminf (fun n ↦ ENNReal.ofReal (X n ω)) atTop ∂μ := by
            exact lintegral_congr_ae hliminf_eq.symm
      _ ≤ liminf (fun n ↦ ∫⁻ ω, ENNReal.ofReal (X n ω) ∂μ) atTop := by
        refine lintegral_liminf_le ?_
        intro n
        have hXn_meas : Measurable (X n) := ((hX.stronglyMeasurable n).mono (ℱ.le n)).measurable
        exact hXn_meas.ennreal_ofReal
  have hμX0_nonneg : 0 ≤ μ[X 0] :=
    integral_nonneg_of_ae (.of_forall fun ω ↦ hX_nonneg 0 ω)
  have hfatou' :
      ENNReal.ofReal (μ[fun ω ↦ -(ℱ.limitProcess (-X) μ ω)]) ≤
        liminf (fun n ↦ ENNReal.ofReal (μ[X n])) atTop := by
    calc
      ENNReal.ofReal (μ[fun ω ↦ -(ℱ.limitProcess (-X) μ ω)]) =
          ∫⁻ ω, ENNReal.ofReal (-(ℱ.limitProcess (-X) μ ω)) ∂μ := by
            exact ofReal_integral_eq_lintegral_ofReal hlimit_int hlimit_nonneg
      _ ≤ liminf (fun n ↦ ∫⁻ ω, ENNReal.ofReal (X n ω) ∂μ) atTop := hfatou
      _ = liminf (fun n ↦ ENNReal.ofReal (μ[X n])) atTop := by
        congr 1
        funext n
        symm
        exact ofReal_integral_eq_lintegral_ofReal (hX.integrable n)
          (.of_forall fun ω ↦ hX_nonneg n ω)
  -- Every time-slice expectation is bounded by the initial expectation.
  have hliminf_bound :
      liminf (fun n ↦ ENNReal.ofReal (μ[X n])) atTop ≤ ENNReal.ofReal (μ[X 0]) := by
    simpa using
      (Filter.liminf_le_liminf
        (Filter.Eventually.of_forall fun n ↦
          (ENNReal.ofReal_le_ofReal_iff hμX0_nonneg).2
            ((supermartingale_expectation_antitone hX) (Nat.zero_le n))) :
        liminf (fun n ↦ ENNReal.ofReal (μ[X n])) atTop ≤
          liminf (fun _ : ℕ ↦ ENNReal.ofReal (μ[X 0])) atTop)
  exact (ENNReal.ofReal_le_ofReal_iff hμX0_nonneg).1 (hfatou'.trans hliminf_bound)

/-- A pointwise nonnegative real-valued discrete-time supermartingale on a finite measure space
has an everywhere-nonnegative almost-sure limit that is strongly measurable for the supremum
of the filtration and has expectation at most the initial expectation. The witness is the
maximum of the signed limit and zero. -/
public theorem Supermartingale.exists_nonneg_limit_of_nonneg
    (hX : Supermartingale X ℱ μ) (hX_nonneg : 0 ≤ X) :
    ∃ X_inf : Ω → ℝ, StronglyMeasurable[⨆ n, ℱ n] X_inf ∧ (∀ ω, 0 ≤ X_inf ω) ∧
      μ[X_inf] ≤ μ[X 0] ∧ ∀ᵐ ω ∂μ, Tendsto (fun n ↦ X n ω) atTop (𝓝 (X_inf ω)) := by
  let signedLimit : Ω → ℝ := fun ω ↦ -(ℱ.limitProcess (-X) μ ω)
  obtain ⟨hlimit_meas, hlimit_tendsto⟩ :=
    hX.stronglyMeasurable_limitProcess_and_ae_tendsto_of_nonneg hX_nonneg
  have htrunc : (fun ω ↦ max (signedLimit ω) 0) =ᵐ[μ] signedLimit := by
    filter_upwards [hX.ae_nonneg_limitProcess_of_nonneg hX_nonneg] with ω hω
    exact max_eq_left hω
  refine ⟨fun ω ↦ max (signedLimit ω) 0, ?_, fun ω ↦ le_max_right _ _, ?_, ?_⟩
  · exact (hlimit_meas.measurable.max measurable_const).stronglyMeasurable
  · exact (integral_congr_ae htrunc).le.trans (hX.integral_limitProcess_le_of_nonneg hX_nonneg)
  · filter_upwards [hlimit_tendsto, htrunc] with ω hω heq
    rw [show max (signedLimit ω) 0 = signedLimit ω from heq]
    exact hω

namespace Submartingale

section

variable {ι : Type*} [Preorder ι] [OrderBot ι]
variable {𝒢 : Filtration ι ‹MeasurableSpace Ω›} {Y : ι → Ω → ℝ}

/-- For a real submartingale `Y` indexed by a preorder with a least time on a finite measure
space, a bound `B` on the positive-part expectations bounds the negative-part expectations
by `B + |μ[Y ⊥]|`. -/
public theorem integral_negPart_le_of_posPart_bound
    (hX : Submartingale Y 𝒢 μ) {B : ℝ}
    (hB : ∀ n, μ[fun ω ↦ (Y n ω)⁺] ≤ B) (n : ι) :
    μ[fun ω ↦ (Y n ω)⁻] ≤ B + |μ[Y ⊥]| := by
  have hmono : μ[Y ⊥] ≤ μ[Y n] :=
    MeasureTheory.submartingale_expectation_monotone hX (bot_le : (⊥ : ι) ≤ n)
  have hdecomp :
      μ[Y n] = μ[fun ω ↦ (Y n ω)⁺] - μ[fun ω ↦ (Y n ω)⁻] := by
    -- Proof comment: decompose the expectation into the positive and negative parts.
    simpa only [Real.coe_toNNReal', PosPart.posPart, NegPart.negPart] using
      integral_eq_integral_pos_part_sub_integral_neg_part (hX.integrable n)
  have hstep : μ[fun ω ↦ (Y n ω)⁻] ≤ μ[fun ω ↦ (Y n ω)⁺] + |μ[Y ⊥]| := by
    -- Proof comment: rearrange the decomposition and bound `-μ[Y ⊥]` by `|μ[Y ⊥]|`.
    linarith [hmono, hdecomp, neg_le_abs (μ[Y ⊥])]
  exact le_trans hstep (add_le_add (hB n) le_rfl)

/-- On a finite measure space, bounded positive-part expectations of a real submartingale
indexed by a preorder with a least time give a uniform `L¹` bound. Monotonicity of the
expectations controls the negative parts. -/
public theorem exists_eLpNorm_one_le_of_posPart_bdd
    (hX : Submartingale Y 𝒢 μ)
    (hpos : BddAbove (Set.range fun n ↦ μ[fun ω ↦ (Y n ω)⁺])) :
    ∃ R : NNReal, ∀ n, eLpNorm (Y n) 1 μ ≤ R := by
  rcases hpos with ⟨B, hBdd⟩
  have hB : ∀ n, μ[fun ω ↦ (Y n ω)⁺] ≤ B := by
    intro n
    exact hBdd (Set.mem_range.2 ⟨n, rfl⟩)
  have hB_nonneg : 0 ≤ B := by
    have hpos_nonneg : 0 ≤ μ[fun ω ↦ (Y ⊥ ω)⁺] := by
      refine integral_nonneg_of_ae ?_
      filter_upwards with ω
      exact posPart_nonneg (Y ⊥ ω)
    exact hpos_nonneg.trans (hB ⊥)
  have hR_nonneg : 0 ≤ 2 * B + |μ[Y ⊥]| := by
    exact add_nonneg (mul_nonneg (by positivity) hB_nonneg) (abs_nonneg _)
  let R : NNReal := NNReal.mk (2 * B + |μ[Y ⊥]|) hR_nonneg
  refine ⟨R, fun n ↦ ?_⟩
  have hnegB : μ[fun ω ↦ (Y n ω)⁻] ≤ B + |μ[Y ⊥]| :=
    integral_negPart_le_of_posPart_bound hX hB n
  have hpos_int : Integrable (fun ω ↦ (Y n ω)⁺) μ := by
    -- Proof comment: the positive part of an integrable real random variable stays integrable.
    simpa only [PosPart.posPart] using (hX.integrable n).pos_part
  have hneg_int : Integrable (fun ω ↦ (Y n ω)⁻) μ := by
    -- Proof comment: the negative part is handled by the same owner API.
    simpa only [NegPart.negPart] using (hX.integrable n).neg_part
  have hnorm_eq : ∀ ω, ‖Y n ω‖ = (Y n ω)⁺ + (Y n ω)⁻ := by
    intro ω
    by_cases hω : 0 ≤ Y n ω
    · -- Proof comment: on the nonnegative branch, the negative part vanishes.
      rw [Real.norm_eq_abs, abs_of_nonneg hω, posPart_eq_self.2 hω, negPart_eq_zero.2 hω, add_zero]
    · have hω' : Y n ω ≤ 0 := le_of_not_ge hω
      -- Proof comment: on the nonpositive branch, the positive part vanishes and the negative
      -- part records `-Y n ω`.
      rw [Real.norm_eq_abs, abs_of_nonpos hω', posPart_eq_zero.2 hω', negPart_eq_neg.2 hω',
        zero_add]
  have hnorm_bound : ∫ ω, ‖Y n ω‖ ∂μ ≤ 2 * B + |μ[Y ⊥]| := by
    -- Proof comment: rewrite the norm as positive part plus negative part, then apply the two
    -- uniform expectation bounds.
    calc
      ∫ ω, ‖Y n ω‖ ∂μ = ∫ ω, ((Y n ω)⁺ + (Y n ω)⁻) ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards with ω
        exact hnorm_eq ω
      _ = μ[fun ω ↦ (Y n ω)⁺] + μ[fun ω ↦ (Y n ω)⁻] := by
        rw [integral_add hpos_int hneg_int]
      _ ≤ B + (B + |μ[Y ⊥]|) := add_le_add (hB n) hnegB
      _ = 2 * B + |μ[Y ⊥]| := by ring
  -- Proof comment: convert the real `L¹` bound into the owner `eLpNorm` bound using the canonical
  -- `p = 1` normalization.
  calc
    eLpNorm (Y n) 1 μ = ENNReal.ofReal (∫ ω, ‖Y n ω‖ ∂μ) := by
      rw [eLpNorm_one_eq_lintegral_enorm (hX.integrable n).aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_enorm (hX.integrable n)]
    _ ≤ ENNReal.ofReal (2 * B + |μ[Y ⊥]|) :=
      ENNReal.ofReal_le_ofReal hnorm_bound
    _ = R := by
      simpa [R] using (ENNReal.ofReal_eq_coe_nnreal hR_nonneg)

end

/-- On a finite measure space, bounded positive-part expectations of a real submartingale
indexed by `ℕ` give a uniform `L¹` bound. Monotonicity of the expectations controls
the negative parts. -/
public theorem exists_eLpNorm_one_le_of_bddAbove_integral_posPart
    (hX : Submartingale X ℱ μ)
    (hpos : BddAbove (Set.range fun n ↦ μ[fun ω ↦ (X n ω)⁺])) :
    ∃ R : NNReal, ∀ n, eLpNorm (X n) 1 μ ≤ R := by
  rcases hpos with ⟨B, hBdd⟩
  have hB : ∀ n, μ[fun ω ↦ (X n ω)⁺] ≤ B := by
    intro n
    exact hBdd (Set.mem_range.2 ⟨n, rfl⟩)
  have hB_nonneg : 0 ≤ B := by
    have hpos_nonneg : 0 ≤ μ[fun ω ↦ (X 0 ω)⁺] := by
      refine integral_nonneg_of_ae ?_
      filter_upwards with ω
      exact posPart_nonneg (X 0 ω)
    exact hpos_nonneg.trans (hB 0)
  have hR_nonneg : 0 ≤ 2 * B + |μ[X 0]| := by
    exact add_nonneg (mul_nonneg (by positivity) hB_nonneg) (abs_nonneg _)
  let R : NNReal := NNReal.mk (2 * B + |μ[X 0]|) hR_nonneg
  refine ⟨R, fun n ↦ ?_⟩
  have hnegB : μ[fun ω ↦ (X n ω)⁻] ≤ B + |μ[X 0]| :=
    integral_negPart_le_of_posPart_bound hX hB n
  have hpos_int : Integrable (fun ω ↦ (X n ω)⁺) μ := by
    -- Proof comment: the positive part of an integrable real random variable stays integrable.
    simpa only [PosPart.posPart] using (hX.integrable n).pos_part
  have hneg_int : Integrable (fun ω ↦ (X n ω)⁻) μ := by
    -- Proof comment: the negative part is handled by the same owner API.
    simpa only [NegPart.negPart] using (hX.integrable n).neg_part
  have hnorm_eq : ∀ ω, ‖X n ω‖ = (X n ω)⁺ + (X n ω)⁻ := by
    intro ω
    by_cases hω : 0 ≤ X n ω
    · -- Proof comment: on the nonnegative branch, the negative part vanishes.
      rw [Real.norm_eq_abs, abs_of_nonneg hω, posPart_eq_self.2 hω, negPart_eq_zero.2 hω, add_zero]
    · have hω' : X n ω ≤ 0 := le_of_not_ge hω
      -- Proof comment: on the nonpositive branch, the positive part vanishes and the negative
      -- part records `-X n ω`.
      rw [Real.norm_eq_abs, abs_of_nonpos hω', posPart_eq_zero.2 hω', negPart_eq_neg.2 hω',
        zero_add]
  have hnorm_bound : ∫ ω, ‖X n ω‖ ∂μ ≤ 2 * B + |μ[X 0]| := by
    -- Proof comment: rewrite the norm as positive part plus negative part, then apply the two
    -- uniform expectation bounds.
    calc
      ∫ ω, ‖X n ω‖ ∂μ = ∫ ω, ((X n ω)⁺ + (X n ω)⁻) ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards with ω
        exact hnorm_eq ω
      _ = μ[fun ω ↦ (X n ω)⁺] + μ[fun ω ↦ (X n ω)⁻] := by
        rw [integral_add hpos_int hneg_int]
      _ ≤ B + (B + |μ[X 0]|) := add_le_add (hB n) hnegB
      _ = 2 * B + |μ[X 0]| := by ring
  -- Proof comment: convert the real `L¹` bound into the owner `eLpNorm` bound using the canonical
  -- `p = 1` normalization.
  calc
    eLpNorm (X n) 1 μ = ENNReal.ofReal (∫ ω, ‖X n ω‖ ∂μ) := by
      rw [eLpNorm_one_eq_lintegral_enorm (hX.integrable n).aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_enorm (hX.integrable n)]
    _ ≤ ENNReal.ofReal (2 * B + |μ[X 0]|) :=
      ENNReal.ofReal_le_ofReal hnorm_bound
    _ = R := by
      simpa [R] using (ENNReal.ofReal_eq_coe_nnreal hR_nonneg)

/-- On a finite measure space, if a real-valued discrete submartingale has bounded expectations of
its positive parts, then its canonical limit process is integrable and the submartingale converges
to it almost surely. -/
public theorem integrable_limitProcess_and_ae_tendsto_of_bddAbove_integral_posPart
    (hX : Submartingale X ℱ μ)
    (hpos : BddAbove (Set.range fun n ↦ μ[fun ω ↦ (X n ω)⁺])) :
    Integrable (ℱ.limitProcess X μ) μ ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n ↦ X n ω) atTop (𝓝 (ℱ.limitProcess X μ ω)) := by
  obtain ⟨R, hR⟩ := exists_eLpNorm_one_le_of_bddAbove_integral_posPart hX hpos
  refine ⟨(hX.memLp_limitProcess hR).integrable le_rfl, hX.ae_tendsto_limitProcess hR⟩

end Submartingale

/-
The following notice applies to ae_exists_tendsto_and_summable_of_condExp_le.
SPDX-License-Identifier: MIT
SPDX-FileCopyrightText: 2025 Shangtong Zhang <shangtong.zhang.cs@gmail.com>
Authors: Shangtong Zhang
-/

/-- On a finite measure space, let an adapted real process and a sequence of decrements
both have integrable, almost surely nonnegative terms. If the one-step conditional
expectation of the process is bounded above by its current value minus the decrement
plus a deterministic nonnegative summable error, then almost every path has a finite
limit and a summable sequence of decrements. -/
public theorem ae_exists_tendsto_and_summable_of_condExp_le
    {D : ℕ → Ω → ℝ} {e : ℕ → ℝ}
    (hAdapt : Adapted ℱ X)
    (hXInt : ∀ n, Integrable (X n) μ)
    (hXNonneg : ∀ n, 0 ≤ᵐ[μ] X n)
    (hDInt : ∀ n, Integrable (D n) μ)
    (hDNonneg : ∀ n, 0 ≤ᵐ[μ] D n)
    (heNonneg : ∀ n, 0 ≤ e n)
    (heSum : Summable e)
    (hDrift : ∀ n,
      μ[X (n + 1) | ℱ n] ≤ᵐ[μ] (fun ω => X n ω - D n ω + e n)) :
    ∀ᵐ ω ∂μ, (∃ c : ℝ, Tendsto (fun n => X n ω) atTop (𝓝 c)) ∧
      Summable (fun n => D n ω) := by
  let tail : ℕ → ℝ := fun n => ∑' k, e (k + n)
  have htail (n : ℕ) : tail n = e n + tail (n + 1) := by
    have h₁ : (∑ k ∈ Finset.range n, e k) + tail n = ∑' k, e k :=
      heSum.sum_add_tsum_nat_add n
    have h₂ : (∑ k ∈ Finset.range (n + 1), e k) + tail (n + 1) = ∑' k, e k :=
      heSum.sum_add_tsum_nat_add (n + 1)
    rw [Finset.sum_range_succ] at h₂
    linarith
  have htailZero : Tendsto tail atTop (𝓝 0) := by
    simpa only [sub_self] using
      (heSum.tendsto_sum_tsum_nat.const_sub (∑' k, e k)).congr
        (fun n => (eq_sub_of_add_eq' (heSum.sum_add_tsum_nat_add n)).symm)
  let W : ℕ → Ω → ℝ := fun n ω => -(X n ω + tail n)
  have hWInt (n : ℕ) : Integrable (W n) μ :=
    ((hXInt n).add (integrable_const (tail n))).neg
  have hWNonpos (n : ℕ) : W n ≤ᵐ[μ] 0 := by
    filter_upwards [hXNonneg n] with ω hω
    exact neg_nonpos.mpr (add_nonneg hω (tsum_nonneg fun k => heNonneg (k + n)))
  have hWStep (n : ℕ) : W n + D n ≤ᵐ[μ] μ[W (n + 1) | ℱ n] := by
    have hCond :
        μ[W (n + 1) | ℱ n] =ᵐ[μ] (fun ω => -(μ[X (n + 1) | ℱ n] ω + tail (n + 1))) := by
      change μ[-(X (n + 1) + fun _ => tail (n + 1)) | ℱ n] =ᵐ[μ] _
      refine (condExp_neg _ _).trans ?_
      have hAdd := condExp_add (hXInt (n + 1)) (integrable_const (tail (n + 1))) (ℱ n)
      rw [condExp_const (ℱ.le n)] at hAdd
      exact hAdd.neg
    filter_upwards [hDrift n, hCond] with ω hω hEq
    change -(X n ω + tail n) + D n ω ≤ μ[W (n + 1) | ℱ n] ω
    rw [hEq, htail n]
    linarith
  have hWSub : Submartingale W ℱ μ := by
    refine submartingale_nat (fun n => ((hAdapt n).stronglyMeasurable.add
      stronglyMeasurable_const).neg) hWInt ?_
    intro n
    filter_upwards [hWStep n, hDNonneg n] with ω hStep hNonneg
    exact le_trans (le_add_of_nonneg_right hNonneg) hStep
  have hPosBound : BddAbove (Set.range fun n => μ[fun ω => (W n ω)⁺]) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    apply integral_nonpos_of_ae
    filter_upwards [hWNonpos n] with ω hω
    exact (posPart_eq_zero.2 hω).le
  obtain ⟨R, hR⟩ := hWSub.exists_eLpNorm_one_le_of_bddAbove_integral_posPart hPosBound
  have hExpStep (n : ℕ) : μ[D n] ≤ μ[W (n + 1)] - μ[W n] := by
    have h := integral_mono_ae ((hWInt n).add (hDInt n)) integrable_condExp (hWStep n)
    rw [integral_add' (hWInt n) (hDInt n), integral_condExp (ℱ.le n)] at h
    exact le_sub_iff_add_le'.mpr h
  have hExpSum : Summable (fun n => μ[D n]) := by
    let a : ℕ → ℝ := fun n => μ[D n]
    let b : ℕ → ℝ := fun n => μ[W n]
    refine summable_of_sum_range_le (f := a) (c := -b 0)
      (fun n => integral_nonneg_of_ae (hDNonneg n)) ?_
    intro n
    calc
      (∑ k ∈ Finset.range n, a k) ≤ ∑ k ∈ Finset.range n, (b (k + 1) - b k) :=
        Finset.sum_le_sum fun k _ => hExpStep k
      _ = b n - b 0 := Finset.sum_range_sub b n
      _ ≤ -b 0 := by
        have hb : b n ≤ 0 := integral_nonpos_of_ae (hWNonpos n)
        linarith
  let Dm : ℕ → Ω → ℝ := fun n => (hDInt n).aemeasurable.mk (D n)
  have hDm (n : ℕ) : D n =ᵐ[μ] Dm n := (hDInt n).aemeasurable.ae_eq_mk
  have hDmSum : Summable (fun n => μ[Dm n]) :=
    hExpSum.congr fun n => integral_congr_ae (hDm n)
  have hDmAe := ae_summable_of_summable_integral
    (fun n => (hDInt n).congr (hDm n))
    (fun n => (hDInt n).aemeasurable.measurable_mk)
    (fun n => (hDNonneg n).trans_eq (hDm n)) hDmSum
  filter_upwards [hWSub.exists_ae_tendsto_of_bdd hR, hDmAe, ae_all_iff.mpr hDm]
    with ω hW hSum hEq
  obtain ⟨c, hc⟩ := hW
  refine ⟨⟨-c, ?_⟩, hSum.congr fun n => (hEq n).symm⟩
  have hConv := (hc.neg.sub htailZero)
  rw [sub_zero] at hConv
  refine hConv.congr fun n => ?_
  dsimp [W]
  ring

/-- On a finite measure space, the canonical limit process of a uniformly integrable
submartingale is integrable. This applies to martingales via `Martingale.submartingale`. -/
public theorem Submartingale.integrable_limitProcess_of_uniformIntegrable
    (hX : Submartingale X ℱ μ) (hUI : UniformIntegrable X 1 μ) :
    Integrable (ℱ.limitProcess X μ) μ := by
  obtain ⟨R, hR⟩ := hUI.2
  exact (hX.memLp_limitProcess hR).integrable le_rfl

/-- On a finite measure space, the signed limit `ω ↦ -(ℱ.limitProcess (-X) μ ω)`
of a uniformly integrable supermartingale is integrable. -/
public theorem Supermartingale.integrable_limitProcess_of_uniformIntegrable
    (hX : Supermartingale X ℱ μ) (hUI : UniformIntegrable X 1 μ) :
    Integrable (fun ω ↦ -(ℱ.limitProcess (-X) μ ω)) μ := by
  have h_limit :
      Integrable (ℱ.limitProcess (-X) μ) μ :=
    Submartingale.integrable_limitProcess_of_uniformIntegrable hX.neg
      (uniformIntegrable_neg hUI)
  change Integrable (fun ω ↦ -(ℱ.limitProcess (-X) μ ω)) μ
  simpa using h_limit.neg

/-- On a finite measure space, a uniformly integrable supermartingale converges almost
everywhere to `ω ↦ -(ℱ.limitProcess (-X) μ ω)`. -/
public theorem Supermartingale.ae_tendsto_limitProcess_of_uniformIntegrable
    (hX : Supermartingale X ℱ μ) (hUI : UniformIntegrable X 1 μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ X n ω) atTop (𝓝 (-(ℱ.limitProcess (-X) μ ω))) := by
  have h_neg_tendsto :
      ∀ᵐ ω ∂μ, Tendsto (fun n ↦ -X n ω) atTop (𝓝 (ℱ.limitProcess (-X) μ ω)) :=
    hX.neg.ae_tendsto_limitProcess_of_uniformIntegrable (uniformIntegrable_neg hUI)
  filter_upwards [h_neg_tendsto] with ω hω
  simpa using hω.neg

/-- On a finite measure space, a uniformly integrable supermartingale converges in `L¹`
to `ω ↦ -(ℱ.limitProcess (-X) μ ω)`. -/
public theorem Supermartingale.tendsto_eLpNorm_one_limitProcess
    (hX : Supermartingale X ℱ μ) (hUI : UniformIntegrable X 1 μ) :
    Tendsto (fun n ↦ eLpNorm (X n - (fun ω ↦ -(ℱ.limitProcess (-X) μ ω))) 1 μ) atTop (𝓝 0) := by
  have h_neg_tendsto :
      Tendsto (fun n ↦ eLpNorm (-X n - ℱ.limitProcess (-X) μ) 1 μ) atTop (𝓝 0) :=
    hX.neg.tendsto_eLpNorm_one_limitProcess (uniformIntegrable_neg hUI)
  have h_eq :
      (fun n ↦ eLpNorm (X n - (fun ω ↦ -(ℱ.limitProcess (-X) μ ω))) 1 μ) =
        fun n ↦ eLpNorm (-X n - ℱ.limitProcess (-X) μ) 1 μ := by
    funext n
    calc
      eLpNorm (X n - (fun ω ↦ -(ℱ.limitProcess (-X) μ ω))) 1 μ =
          eLpNorm (-(-X n - ℱ.limitProcess (-X) μ)) 1 μ := by
            refine eLpNorm_congr_ae (.of_forall fun ω ↦ ?_)
            simp [sub_eq_add_neg, add_comm]
      _ = eLpNorm (-X n - ℱ.limitProcess (-X) μ) 1 μ := by
            rw [eLpNorm_neg]
  rw [h_eq]
  exact h_neg_tendsto

-- Proof sketch: combine the `L¹` convergence of `X` to `ℱ.limitProcess X μ` with continuity of
-- conditional expectation in `L¹`, then pass to the limit in the submartingale inequalities
-- `X n ≤ 𝔼[X m | ℱ n]` for `m ≥ n`.
/-- On a finite measure space, each time slice of a uniformly integrable submartingale
is almost surely bounded above by the conditional expectation of its canonical
limit process given the filtration at that time. -/
public theorem Submartingale.ae_le_condExp_limitProcess_of_uniformIntegrable
    (hX : Submartingale X ℱ μ) (hUI : UniformIntegrable X 1 μ) (n : ℕ) :
    X n ≤ᵐ[μ] μ[ℱ.limitProcess X μ | ℱ n] := by
  let L : Ω → ℝ := ℱ.limitProcess X μ
  have hLInt : Integrable L μ := by
    -- Proof comment: the limiting process is integrable by the uniform-integrability theorem above.
    simpa [L] using Submartingale.integrable_limitProcess_of_uniformIntegrable hX hUI
  have hNegPartAesm :
      AEStronglyMeasurable (fun ω ↦ (μ[L | ℱ n] ω - X n ω)⁻) μ := by
    -- The limit gap is `ℱ n`-measurable, so its negative part is a.e. strongly
    -- measurable as required for `eLpNorm_mono_ae`.
    exact continuous_negPart.comp_aestronglyMeasurable
      (((stronglyMeasurable_condExp.mono (ℱ.le n)).sub
        ((hX.stronglyMeasurable n).mono (ℱ.le n))).aestronglyMeasurable)
  have hCondExpErrorTends :
      Tendsto (fun m ↦ eLpNorm (μ[X m - L | ℱ n]) 1 μ) atTop (𝓝 0) := by
    -- Proof comment: conditional expectation is an `L¹` contraction, so the conditional
    -- expectation of the error inherits the `L¹` convergence to the limit process.
    have hLimitTends :
        Tendsto (fun m ↦ eLpNorm (X m - L) 1 μ) atTop (𝓝 0) := by
      simpa [L] using hX.tendsto_eLpNorm_one_limitProcess hUI
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLimitTends
      (fun _ ↦ zero_le) ?_
    intro m
    exact eLpNorm_condExp_le_eLpNorm (μ := μ) (m := ℱ n) (X m - L) le_rfl
  have hGapNonneg :
      ∀ m ≥ n, 0 ≤ᵐ[μ] μ[X m - L | ℱ n] + (μ[L | ℱ n] - X n) := by
    intro m hm
    have hRewrite :
        μ[X m - X n | ℱ n] =ᵐ[μ] μ[X m - L | ℱ n] + (μ[L | ℱ n] - X n) := by
      -- Proof comment: split the increment `X m - X n` into the error term `X m - L` and the
      -- limit gap `L - X n`, then rewrite the latter conditional expectation using adaptedness.
      calc
        μ[X m - X n | ℱ n] =ᵐ[μ] μ[(X m - L) + (L - X n) | ℱ n] := by
          exact condExp_congr_ae <| Filter.Eventually.of_forall fun ω ↦ by
            change X m ω - X n ω = (X m ω - L ω) + (L ω - X n ω)
            ring
        _ =ᵐ[μ] μ[X m - L | ℱ n] + μ[L - X n | ℱ n] := by
          exact condExp_add ((hX.integrable m).sub hLInt) (hLInt.sub (hX.integrable n)) (ℱ n)
        _ =ᵐ[μ] μ[X m - L | ℱ n] + (μ[L | ℱ n] - X n) := by
          have hGapCondExp :
              μ[L - X n | ℱ n] =ᵐ[μ] μ[L | ℱ n] - X n := by
            refine (condExp_sub hLInt (hX.integrable n) (ℱ n)).trans ?_
            exact Filter.Eventually.of_forall fun ω ↦ by
              rw [condExp_of_stronglyMeasurable (ℱ.le n) (hX.stronglyMeasurable n)
                (hX.integrable n)]
          exact EventuallyEq.rfl.add hGapCondExp
    exact (hX.condExp_sub_nonneg hm).trans hRewrite.le
  have hNegPartBound :
      ∀ m ≥ n,
        eLpNorm (fun ω ↦ (μ[L | ℱ n] ω - X n ω)⁻) 1 μ ≤ eLpNorm (μ[X m - L | ℱ n]) 1 μ := by
    intro m hm
    -- Proof comment: pointwise nonnegativity of the rewritten increment bounds the negative part
    -- of the limit gap by the absolute conditional-expectation error.
    refine eLpNorm_mono_ae hNegPartAesm ?_
    filter_upwards [hGapNonneg m hm] with ω hω
    have hω' :
        0 ≤ μ[X m - L | ℱ n] ω + (μ[L | ℱ n] ω - X n ω) := by
      simpa [Pi.add_apply, Pi.sub_apply] using hω
    by_cases hGap : 0 ≤ μ[L | ℱ n] ω - X n ω
    · rw [negPart_eq_zero.2 hGap]
      simp
    · have hGap' : μ[L | ℱ n] ω - X n ω < 0 := lt_of_not_ge hGap
      have hErrNonneg : 0 ≤ μ[X m - L | ℱ n] ω := by
        linarith
      rw [negPart_eq_neg.2 (le_of_lt hGap'), norm_neg, Real.norm_eq_abs, abs_of_neg hGap',
        Real.norm_eq_abs, abs_of_nonneg hErrNonneg]
      linarith
  have hNegPartNormTendsToZero :
      Tendsto (fun _ : ℕ ↦ eLpNorm (fun ω ↦ (μ[L | ℱ n] ω - X n ω)⁻) 1 μ) atTop (𝓝 0) := by
    -- Proof comment: the negative-part seminorm is squeezed between `0` and the vanishing
    -- conditional-expectation error seminorm.
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hCondExpErrorTends
      (Filter.Eventually.of_forall fun _ ↦ zero_le) ?_
    exact show
        ∀ᶠ m in atTop,
          (fun _ : ℕ ↦ eLpNorm (fun ω ↦ (μ[L | ℱ n] ω - X n ω)⁻) 1 μ) m ≤
            eLpNorm (μ[X m - L | ℱ n]) 1 μ from
      Filter.eventually_atTop.2 ⟨n, fun m hm ↦ hNegPartBound m hm⟩
  have hNegPartNormZero :
      eLpNorm (fun ω ↦ (μ[L | ℱ n] ω - X n ω)⁻) 1 μ = 0 :=
    tendsto_nhds_unique tendsto_const_nhds hNegPartNormTendsToZero
  have hNegPartZero :
      (fun ω ↦ (μ[L | ℱ n] ω - X n ω)⁻) =ᵐ[μ] 0 := by
    -- Proof comment: vanishing `eLpNorm` forces the negative part itself to vanish a.e.
    exact (eLpNorm_eq_zero_iff one_ne_zero).1 hNegPartNormZero
  -- Proof comment: zero negative part is exactly the almost-sure order relation we need.
  filter_upwards [hNegPartZero] with ω hω
  exact sub_nonneg.mp ((negPart_eq_zero).mp hω)

-- Proof sketch: apply the previous submartingale result to `-X`, identify the limiting random
-- variable of `-X` with `fun ω ↦ -ℱ.limitProcess (-X) μ ω`, and rewrite the conditional
-- expectation using `condExp_neg`.
/-- On a finite measure space, each time slice of a uniformly integrable supermartingale
is almost surely bounded below by the conditional expectation of its signed limit
`ω ↦ -(ℱ.limitProcess (-X) μ ω)` given the filtration at that time. -/
public theorem Supermartingale.ae_ge_condExp_limitProcess_of_uniformIntegrable
    (hX : Supermartingale X ℱ μ) (hUI : UniformIntegrable X 1 μ) (n : ℕ) :
    μ[fun ω ↦ -ℱ.limitProcess (-X) μ ω | ℱ n] ≤ᵐ[μ] X n := by
  have h_neg_le :
      -X n ≤ᵐ[μ] μ[ℱ.limitProcess (-X) μ | ℱ n] :=
    Submartingale.ae_le_condExp_limitProcess_of_uniformIntegrable hX.neg
      (uniformIntegrable_neg hUI) n
  have h_neg_ge :
      -μ[ℱ.limitProcess (-X) μ | ℱ n] ≤ᵐ[μ] X n :=
    h_neg_le.mono fun ω hω ↦ by
      simpa using neg_le_neg hω
  exact (condExp_neg (ℱ.limitProcess (-X) μ) (ℱ n)).le.trans h_neg_ge

section

variable {Ω : Type u} {mΩ : MeasurableSpace Ω}
variable {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} {X : ℕ → Ω → ℝ}
variable [IsFiniteMeasure μ]

/-- A real-valued martingale on a finite measure space that is uniformly integrable in `L¹`
extends to a martingale on `ℕ∞` by adjoining its canonical limit `ℱ.limitProcess X μ`
at the terminal σ-algebra `⨆ n, ℱ n`. -/
public theorem Martingale.withInfinity_limitProcess
    (hX : Martingale X ℱ μ) (hUI : UniformIntegrable X 1 μ) :
    Martingale
      (show ℕ∞ → Ω → ℝ from ENat.recTopCoe (ℱ.limitProcess X μ) X)
      (ℱ.withInfinity) μ := by
  exact martingale_withInfinity_of_ae_eq_condExp
    hX.stronglyAdapted
    stronglyMeasurable_limitProcess
    (MeasureTheory.Submartingale.integrable_limitProcess_of_uniformIntegrable hX.submartingale hUI)
    (fun n ↦ (hX.ae_eq_condExp_limitProcess hUI n).symm)

/-- A real-valued submartingale on a finite measure space that is uniformly integrable in `L¹`
extends to a submartingale on `ℕ∞` by adjoining its canonical limit `ℱ.limitProcess X μ`
at the terminal σ-algebra `⨆ n, ℱ n`. -/
public theorem Submartingale.withInfinity_limitProcess
    (hX : Submartingale X ℱ μ) (hUI : UniformIntegrable X 1 μ) :
    Submartingale
      (show ℕ∞ → Ω → ℝ from ENat.recTopCoe (ℱ.limitProcess X μ) X)
      (ℱ.withInfinity) μ := by
  exact Submartingale.withInfinity_of_ae_le_condExp
    hX
    stronglyMeasurable_limitProcess
    (MeasureTheory.Submartingale.integrable_limitProcess_of_uniformIntegrable hX hUI)
    (MeasureTheory.Submartingale.ae_le_condExp_limitProcess_of_uniformIntegrable hX hUI)

/-- A real-valued supermartingale on a finite measure space that is uniformly integrable in `L¹`
extends to a supermartingale on `ℕ∞` by adjoining the signed limit
`ω ↦ -(ℱ.limitProcess (-X) μ ω)` at the terminal σ-algebra `⨆ n, ℱ n`. -/
public theorem Supermartingale.withInfinity_limitProcess
    (hX : Supermartingale X ℱ μ) (hUI : UniformIntegrable X 1 μ) :
    Supermartingale
      (show ℕ∞ → Ω → ℝ from ENat.recTopCoe (fun ω ↦ -(ℱ.limitProcess (-X) μ ω)) X)
      (ℱ.withInfinity) μ := by
  exact Supermartingale.withInfinity_of_condExp_ae_le
    hX
    MeasureTheory.Filtration.stronglyMeasurable_neg_limitProcess
    (MeasureTheory.Supermartingale.integrable_limitProcess_of_uniformIntegrable hX hUI)
    (MeasureTheory.Supermartingale.ae_ge_condExp_limitProcess_of_uniformIntegrable hX hUI)

end

section

variable {Ω : Type u} [mΩ : MeasurableSpace Ω]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
/-- If the pathwise supremum of the absolute martingale increments has finite expectation,
its real value bounds every increment simultaneously almost surely. -/
private lemma ae_abs_increment_le_toReal_iSup
    (hX : Martingale X ℱ μ)
    (hinc : (∫⁻ ω, (⨆ n : ℕ, ENNReal.ofReal |X (n + 1) ω - X n ω|) ∂μ) < (⊤ : ENNReal)) :
    ∀ᵐ ω ∂μ, ∀ n, |X (n + 1) ω - X n ω| ≤
      (⨆ m : ℕ, ENNReal.ofReal |X (m + 1) ω - X m ω|).toReal := by
  have hmeas : Measurable (fun ω ↦ ⨆ n : ℕ, ENNReal.ofReal |X (n + 1) ω - X n ω|) := by
    refine Measurable.iSup fun n ↦ ?_
    have hn (i : ℕ) : Measurable (X i) :=
      ((hX.stronglyMeasurable i).mono (ℱ.le i)).measurable
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using
      (((hn (n + 1)).sub (hn n)).norm.ennreal_ofReal)
  have hfinite : ∀ᵐ ω ∂μ, (⨆ n : ℕ, ENNReal.ofReal |X (n + 1) ω - X n ω|) < ⊤ :=
    ae_lt_top hmeas hinc.ne
  -- Proof comment: once the envelope is finite, each summand sits below its `iSup`, so taking
  -- `toReal` yields the desired deterministic-time real inequality.
  filter_upwards [hfinite] with ω hω n
  have hle : ENNReal.ofReal |X (n + 1) ω - X n ω| ≤ (⨆ n : ℕ, ENNReal.ofReal |X (n + 1) ω - X n ω|) := by
    exact le_iSup (fun m : ℕ ↦ ENNReal.ofReal |X (m + 1) ω - X m ω|) n
  exact (ENNReal.ofReal_le_iff_le_toReal hω.ne).1 hle

omit mΩ in
/-- A path starting at zero and stopped at its first hit of the closed upper ray at a
nonnegative barrier `r` stays below `r + B` if every absolute increment is at most `B`. -/
private lemma stoppedAbove_le_add_of_abs_increment_le
    {f : ℕ → Ω → ℝ} {r B : ℝ} {ω : Ω}
    (hr : 0 ≤ r) (hf0 : f 0 ω = 0)
    (hbdd : ∀ n, |f (n + 1) ω - f n ω| ≤ B) :
    ∀ n, MeasureTheory.stoppedAbove f r n ω ≤ r + B := by
  intro i
  change f (min (i : ℕ∞) (leastGE f r ω)).untopA ω ≤ r + B
  by_cases h_zero : (min (i : ℕ∞) (leastGE f r ω)).untopA = 0
  · rw [h_zero, hf0]
    exact add_nonneg hr ((abs_nonneg _).trans (hbdd 0))
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_one_of_ne_zero h_zero
  rw [hk]
  have hlt_hit : (k : ℕ∞) < leastGE f r ω := by
    suffices (k : ℕ∞) < min (i : ℕ∞) (leastGE f r ω) from
      this.trans_le (min_le_right _ _)
    have htop : min (i : ℕ∞) (leastGE f r ω) ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp) (min_le_left _ _)
    lift min (i : ℕ∞) (leastGE f r ω) to ℕ using htop with p
    simp only [untopD_coe_enat, Nat.cast_lt] at hk ⊢
    rw [hk]
    exact Nat.lt_succ_self k
  have hlt_barrier : f k ω < r := by
    have hnotMem := notMem_of_lt_hittingAfter
      (u := f) (s := Set.Ici r) (n := 0) (ω := ω) hlt_hit (Nat.zero_le k)
    exact lt_of_not_ge hnotMem
  -- Proof comment: before the hitting time the path lies below `r`, so the next value can exceed
  -- `r` by at most the size of that final increment.
  have hstep : f (k + 1) ω - r ≤ B := by
    have hsub : f (k + 1) ω - r < f (k + 1) ω - f k ω := by
      exact sub_lt_sub_left hlt_barrier _
    exact hsub.le.trans ((le_abs_self _).trans (hbdd k))
  linarith

/-- If the supremum of the absolute increments of a martingale has finite expectation,
its centered process stopped at a fixed natural upper barrier converges almost surely. -/
private lemma ae_exists_tendsto_stoppedAbove_centered
    (hX : Martingale X ℱ μ)
    (hinc : (∫⁻ ω, (⨆ n : ℕ, ENNReal.ofReal |X (n + 1) ω - X n ω|) ∂μ) < (⊤ : ENNReal))
    (K : ℕ) :
    ∀ᵐ ω ∂μ, ∃ c : ℝ,
      Tendsto (fun n ↦ MeasureTheory.stoppedAbove (centeredProcess X) K n ω) atTop (𝓝 c) := by
  let Y : ℕ → Ω → ℝ := centeredProcess X
  have hY : Martingale Y ℱ μ := hX.centered
  have hmeas : Measurable (fun ω ↦ ⨆ n : ℕ, ENNReal.ofReal |X (n + 1) ω - X n ω|) := by
    refine Measurable.iSup fun n ↦ ?_
    have hn (i : ℕ) : Measurable (X i) :=
      ((hX.stronglyMeasurable i).mono (ℱ.le i)).measurable
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using
      (((hn (n + 1)).sub (hn n)).norm.ennreal_ofReal)
  have hEnvInt :
      Integrable (fun ω ↦ (⨆ n : ℕ, ENNReal.ofReal |X (n + 1) ω - X n ω|).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top hmeas.aemeasurable hinc.ne
  have hYbdd : ∀ᵐ ω ∂μ, ∀ n, |Y (n + 1) ω - Y n ω| ≤
      (⨆ m : ℕ, ENNReal.ofReal |X (m + 1) ω - X m ω|).toReal := by
    filter_upwards [ae_abs_increment_le_toReal_iSup (X := X) hX hinc] with ω hω n
    have hstep : Y (n + 1) ω - Y n ω = X (n + 1) ω - X n ω := by
      simpa [Y] using congrFun (centeredProcess_sub_eq X n) ω
    simpa [hstep] using hω n
  have hpos :
      BddAbove (Set.range fun n ↦ μ[fun ω ↦ (MeasureTheory.stoppedAbove Y K n ω)⁺]) := by
    refine ⟨∫ ω, ((K : ℝ) + (⨆ n : ℕ, ENNReal.ofReal |X (n + 1) ω - X n ω|).toReal) ∂μ, ?_⟩
    rintro x ⟨n, rfl⟩
    have hStoppedInt : Integrable (MeasureTheory.stoppedAbove Y K n) μ :=
      (hY.submartingale.stoppedAbove K).integrable n
    have hbound :
        ∀ᵐ ω ∂μ,
          (MeasureTheory.stoppedAbove Y K n ω)⁺ ≤ K + (⨆ n : ℕ, ENNReal.ofReal |X (n + 1) ω - X n ω|).toReal := by
      -- Proof comment: combine the pathwise overshoot estimate with the nonnegativity of the
      -- envelope to dominate the positive part of the stopped process.
      filter_upwards [hYbdd] with ω hω
      have hstop :
          MeasureTheory.stoppedAbove Y K n ω ≤ K + (⨆ n : ℕ, ENNReal.ofReal |X (n + 1) ω - X n ω|).toReal :=
        stoppedAbove_le_add_of_abs_increment_le
          (f := Y) (r := K) (ω := ω) (show 0 ≤ (K : ℝ) by exact_mod_cast Nat.zero_le K)
          (by simp [Y]) hω n
      have hnonneg : 0 ≤ K + (⨆ n : ℕ, ENNReal.ofReal |X (n + 1) ω - X n ω|).toReal := by positivity
      by_cases hproc : 0 ≤ MeasureTheory.stoppedAbove Y K n ω
      · rwa [posPart_eq_self.2 hproc]
      · rw [posPart_eq_zero.2 (le_of_not_ge hproc)]
        exact hnonneg
    exact integral_mono_ae hStoppedInt.pos_part ((integrable_const (K : ℝ)).add hEnvInt) hbound
  have hconv :
      ∀ᵐ ω ∂μ,
        Tendsto (fun n ↦ MeasureTheory.stoppedAbove Y K n ω) atTop
          (𝓝 (ℱ.limitProcess (MeasureTheory.stoppedAbove Y K) μ ω)) :=
    (Submartingale.integrable_limitProcess_and_ae_tendsto_of_bddAbove_integral_posPart
      (X := MeasureTheory.stoppedAbove Y K) (hY.submartingale.stoppedAbove K) hpos).2
  -- The overshoot estimate uniformly bounds the stopped submartingale’s positive-part expectations.
  filter_upwards [hconv] with ω hω
  exact ⟨ℱ.limitProcess (MeasureTheory.stoppedAbove Y K) μ ω, hω⟩

/-- For a real-valued discrete-time martingale on a probability space with integrable pathwise
supremum of the absolute increments, almost every upper-bounded path has a finite real limit. -/
public theorem Martingale.ae_exists_tendsto_of_bddAbove_of_integrable_increments
    (hX : Martingale X ℱ μ)
    (hinc : (∫⁻ ω, (⨆ n : ℕ, ENNReal.ofReal |X (n + 1) ω - X n ω|) ∂μ) < (⊤ : ENNReal)) :
    ∀ᵐ ω ∂μ, BddAbove (Set.range fun n ↦ X n ω) →
      ∃ c : ℝ, Tendsto (fun n ↦ X n ω) atTop (𝓝 c) := by
  let Y : ℕ → Ω → ℝ := centeredProcess X
  have hStoppedAll :
      ∀ᵐ ω ∂μ, ∀ K : ℕ, ∃ c : ℝ,
        Tendsto (fun n ↦ MeasureTheory.stoppedAbove Y K n ω) atTop (𝓝 c) := by
    rw [ae_all_iff]
    intro K
    simpa [Y] using ae_exists_tendsto_stoppedAbove_centered (X := X) hX hinc K
  filter_upwards [hStoppedAll] with ω hω hBddAbove
  have hCenteredBdd : BddAbove (Set.range fun n ↦ Y n ω) := by
    rcases hBddAbove with ⟨b, hb⟩
    refine ⟨b + |X 0 ω|, ?_⟩
    -- Proof comment: subtracting the initial value of each path preserves upper boundedness.
    rintro y ⟨n, rfl⟩
    have hx : X n ω ≤ b := hb (Set.mem_range.2 ⟨n, rfl⟩)
    calc
      Y n ω = X n ω - X 0 ω := by simp [Y, centeredProcess]
      _ ≤ b + |X 0 ω| := by linarith [hx, neg_le_abs (X 0 ω)]
  rcases hCenteredBdd with ⟨b, hb⟩
  obtain ⟨K, hK⟩ := exists_nat_gt b
  have hlt : ∀ n, Y n ω < K := by
    intro n
    exact lt_of_le_of_lt (hb (Set.mem_range.2 ⟨n, rfl⟩)) hK
  have hEq : ∀ n, MeasureTheory.stoppedAbove Y K n ω = Y n ω := by
    intro n
    -- Proof comment: choosing `K` above the whole centered path forces the stopping time to be
    -- `⊤`, so the stopped process is the original centered process.
    have htop : leastGE Y (K : ℝ) ω = ⊤ :=
      hittingAfter_eq_top_iff.mpr fun j _ ↦ fun hj ↦ (not_le_of_gt (hlt j)) hj
    have hle : (n : ℕ∞) ≤ leastGE Y (K : ℝ) ω := by rw [htop]; exact le_top
    exact stoppedProcess_eq_of_le (u := Y) hle
  have hCenteredConv : ∃ c : ℝ, Tendsto (fun n ↦ Y n ω) atTop (𝓝 c) := by
    rcases hω K with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    refine Tendsto.congr' ?_ hc
    exact Filter.Eventually.of_forall hEq
  exact (centeredProcess_exists_tendsto_iff X ω).1 hCenteredConv

/-- If the pathwise supremum of the absolute increments of a real-valued discrete-time
martingale on a probability space has finite expectation, then almost surely convergence to
a finite real limit, boundedness above, and boundedness below are equivalent. -/
public theorem Martingale.ae_tfae_convergence_of_integrable_increment_sup
    (hX : Martingale X ℱ μ)
    (hinc : (∫⁻ ω, (⨆ n : ℕ, ENNReal.ofReal |X (n + 1) ω - X n ω|) ∂μ) < (⊤ : ENNReal)) :
    ∀ᵐ ω ∂μ,
      List.TFAE [(∃ c : ℝ, Tendsto (fun n ↦ X n ω) atTop (𝓝 c)),
        BddAbove (Set.range fun n ↦ X n ω), BddBelow (Set.range fun n ↦ X n ω)] := by
  classical
  have hAbove := hX.ae_exists_tendsto_of_bddAbove_of_integrable_increments hinc
  have hBelow :
      ∀ᵐ ω ∂μ, BddBelow (Set.range fun n ↦ X n ω) →
        ∃ c : ℝ, Tendsto (fun n ↦ X n ω) atTop (𝓝 c) := by
    have hnegEnvelope :
        (fun ω ↦ ⨆ n : ℕ, ENNReal.ofReal
          |(fun n ω ↦ -X n ω) (n + 1) ω - (fun n ω ↦ -X n ω) n ω|) =
          (fun ω ↦ ⨆ n : ℕ, ENNReal.ofReal |X (n + 1) ω - X n ω|) := by
      funext ω
      change (⨆ n : ℕ, ENNReal.ofReal |-X (n + 1) ω - -X n ω|) =
        ⨆ n : ℕ, ENNReal.ofReal |X (n + 1) ω - X n ω|
      congr with n
      exact congrArg ENNReal.ofReal <|
        by simpa [sub_eq_add_neg, add_comm] using abs_sub_comm (X n ω) (X (n + 1) ω)
    have hnegInc :
        (∫⁻ ω, (⨆ n : ℕ, ENNReal.ofReal
          |(fun n ω ↦ -X n ω) (n + 1) ω - (fun n ω ↦ -X n ω) n ω|) ∂μ) < (⊤ : ENNReal) := by
      rw [hnegEnvelope]
      exact hinc
    have hNegAbove :
        ∀ᵐ ω ∂μ,
          BddAbove (Set.range fun n ↦ (fun n ω ↦ -X n ω) n ω) →
            ∃ c : ℝ, Tendsto (fun n ↦ (fun n ω ↦ -X n ω) n ω) atTop (𝓝 c) :=
      Martingale.ae_exists_tendsto_of_bddAbove_of_integrable_increments (X := fun n ω ↦ -X n ω) hX.neg hnegInc
    filter_upwards [hNegAbove] with ω hω hBddBelow
    have hNegBdd : BddAbove (Set.range fun n ↦ -X n ω) := by
      rcases hBddBelow with ⟨b, hb⟩
      refine ⟨-b, ?_⟩
      rintro y ⟨n, rfl⟩
      have hx : b ≤ X n ω := hb (Set.mem_range.2 ⟨n, rfl⟩)
      linarith
    rcases hω hNegBdd with ⟨c, hc⟩
    refine ⟨-c, ?_⟩
    simpa only [neg_neg] using hc.neg
  filter_upwards [hAbove, hBelow] with ω hAboveω hBelowω
  tfae_have 1 ↔ 2 := by
    constructor
    · rintro ⟨c, hc⟩
      exact hc.bddAbove_range
    · intro hBddAbove
      exact hAboveω hBddAbove
  tfae_have 1 ↔ 3 := by
    constructor
    · rintro ⟨c, hc⟩
      exact hc.bddBelow_range
    · intro hBddBelow
      exact hBelowω hBddBelow
  tfae_finish

end

end MeasureTheory

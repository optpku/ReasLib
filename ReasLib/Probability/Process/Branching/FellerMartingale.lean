/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Process.Branching.FellerMoments
public import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Martingale property of the Feller branching diffusion

For a Markov realization with Feller branching transition rows, the real-valued
coordinate process is a martingale under each initial law. The transition rows
have mean equal to the current state. The Markov property extends the resulting
conditional expectation identity from the present state to the natural filtration.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 21.
-/

public section

open Filter MeasureTheory
open scoped ProbabilityTheory

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω]
variable {κ : NNReal → Kernel NNReal NNReal}
variable {P : NNReal → ProbabilityMeasure Ω} {Y : NNReal → Ω → NNReal}

/-- The regular conditional law of the future state `Y (s + t)` given the
present state `Y s` is the kernel row `κ t` evaluated at that present state. -/
private lemma markovRealization_futureCondDistrib_eq_kernelRow
    (hY : IsMarkovProcessRealization κ P Y) (x s t : NNReal) :
    condDistrib (Y (s + t)) (Y s) (P x : Measure Ω) =ᵐ[(P x : Measure Ω).map (Y s)] κ t := by
  -- Local instance justification (proof-local temporary data): conditional-kernel uniqueness infers the finite-kernel class for the lag selected by the realization.
  letI : IsMarkovKernel (κ t) := hY.toKernelTransitions.isMarkovKernel t
  have hpair :
      (P x : Measure Ω).map (fun ω ↦ (Y s ω, Y (s + t) ω)) =
        ((P x : Measure Ω).map (Y s)) ⊗ₘ κ t := by
    -- Proof comment: the pair-law factorization is the joint-law owner needed by `condDistrib`
    -- uniqueness.
    simpa using hY.toKernelTransitions.map_pair_eq_compProd x s t
  -- Proof comment: once the pair law factors, `condDistrib` is the unique conditional kernel of
  -- the future state given the present state.
  simpa using
    (ProbabilityTheory.condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
      (μ := (P x : Measure Ω)) (X := Y s) (Y := Y (s + t))
      (hY.measurable_process s) (hY.measurable_process (s + t)) hpair)

/-- The future coordinate has conditional expectation equal to the present
coordinate when conditioning only on the present-state sigma-algebra. -/
private lemma branchingDiffusion_condExp_coordinate_ae_eq_presentState
    (hY : IsMarkovProcessRealization κ P Y) (hκ : HasFellerBranchingLaplaceRows κ)
    (x s t : NNReal) :
    (P x : Measure Ω)[fun ω ↦ (Y (s + t) ω : ℝ) |
        MeasurableSpace.comap (Y s) inferInstance] =ᵐ[(P x : Measure Ω)]
      fun ω ↦ (Y s ω : ℝ) := by
  let μ : Measure Ω := (P x : Measure Ω)
  let H : Ω → NNReal := Y s
  let next : Ω → NNReal := Y (s + t)
  have hH_meas : Measurable H := by
    -- Proof comment: the present-state map is measurable by the realization interface.
    simpa [H] using hY.measurable_process s
  have hcondExp :
      μ[fun ω ↦ (next ω : ℝ) | MeasurableSpace.comap H inferInstance] =ᵐ[μ]
        fun ω ↦ ∫ z, (z : ℝ) ∂condDistrib next H μ (H ω) := by
    -- Proof comment: identify the present-state conditional expectation as the integral of the
    -- identity observable against the regular conditional law of the future state.
    exact
      ProbabilityTheory.condExp_ae_eq_integral_condDistrib
        (μ := μ) (X := H) (Y := next) hH_meas
        (hY.measurable_process (s + t)).aemeasurable
        (continuous_subtype_val : Continuous fun y : NNReal ↦ (y : ℝ)).stronglyMeasurable
        (by simpa [μ, next] using branchingDiffusion_integrable hY hκ x (s + t))
  have hkernelComp :
      (fun ω ↦ condDistrib next H μ (H ω)) =ᵐ[μ] fun ω ↦ κ t (H ω) := by
    -- Proof comment: pull the identified conditional law back from state space to sample space
    -- through the present-state map.
    exact
      MeasureTheory.ae_eq_comp hH_meas.aemeasurable
        (markovRealization_futureCondDistrib_eq_kernelRow hY x s t)
  have hrewrite :
      (fun ω ↦ ∫ z, (z : ℝ) ∂condDistrib next H μ (H ω)) =ᵐ[μ]
        fun ω ↦ (H ω : ℝ) := by
    -- Proof comment: after replacing the conditional law by `κ t`, the kernel preserves the
    -- coordinate observable in expectation.
    filter_upwards [hkernelComp] with ω hω
    rw [hω]
    exact branchingDiffusionKernelIntegral_id hY hκ t (H ω)
  exact hcondExp.trans hrewrite

/-- On every generated-history event at time `s`, the future coordinate
and the present coordinate have the same restricted integral. -/
private lemma branchingDiffusion_historySetIntegral_futureCoordinate_eq_present
    (hY : IsMarkovProcessRealization κ P Y) (hκ : HasFellerBranchingLaplaceRows κ)
    (x s t : NNReal) {B : Set Ω} (hB : MeasurableSet[generatedFiltrationSpace Y s] B) :
    ∫ ω in B, (Y (s + t) ω : ℝ) ∂(P x : Measure Ω) =
      ∫ ω in B, (Y s ω : ℝ) ∂(P x : Measure Ω) := by
  let μ : Measure Ω := (P x : Measure Ω)
  let H : Ω → NNReal := Y s
  let next : Ω → NNReal := Y (s + t)
  let ν : Measure NNReal := (μ.restrict B).map H
  -- Local instance justification (proof-local temporary data): the composition-product integral lemmas infer kernel classes for the lag selected by the realization.
  letI : IsMarkovKernel (κ t) := hY.toKernelTransitions.isMarkovKernel t
  have hH_meas : Measurable H := by
    simpa [H] using hY.measurable_process s
  have hnext_meas : Measurable next := by
    simpa [next] using hY.measurable_process (s + t)
  have hnext_int : Integrable (fun ω ↦ (next ω : ℝ)) μ := by
    simpa [μ, next] using branchingDiffusion_integrable hY hκ x (s + t)
  have hnext_map_int : Integrable (fun z : NNReal ↦ (z : ℝ)) ((μ.restrict B).map next) := by
    -- Proof comment: restricting the future coordinate keeps integrability, and the pushforward
    -- turns that into integrability of the identity on the restricted future law.
    refine
      (MeasureTheory.integrable_map_measure
        (μ := μ.restrict B) (f := next) (g := fun z : NNReal ↦ (z : ℝ))
        (continuous_subtype_val : Continuous fun z : NNReal ↦ (z : ℝ)).aestronglyMeasurable
        (hnext_meas.aemeasurable : AEMeasurable next (μ.restrict B))).2 ?_
    change Integrable (fun ω ↦ (next ω : ℝ)) (μ.restrict B)
    exact hnext_int.mono_measure Measure.restrict_le_self
  have hrestrict :
      ((μ.restrict B).map next) = (κ t) ∘ₘ ν := by
    -- Proof comment: the event-level Markov property identifies the whole restricted future law.
    simpa [μ, H, next, ν, add_comm t s] using
      hY.toKernelTransitions.restrictMap_eq_kernelComp x s t hB
  have hcomp_int : Integrable (fun z : NNReal ↦ (z : ℝ)) ((κ t) ∘ₘ ν) := by
    simpa [hrestrict] using hnext_map_int
  have hprod_int : Integrable (fun p : NNReal × NNReal ↦ (p.2 : ℝ)) (ν ⊗ₘ κ t) := by
    -- Proof comment: integrability for the composed measure is equivalent to integrability of the
    -- second-coordinate observable on the composition-product measure.
    simpa using
      (MeasureTheory.Measure.integrable_compProd_snd_iff
        (μ := ν) (κ := κ t)
        (f := fun z : NNReal ↦ (z : ℝ))
        (continuous_subtype_val : Continuous fun z : NNReal ↦ (z : ℝ)).aestronglyMeasurable).2
        hcomp_int
  calc
    ∫ ω in B, (next ω : ℝ) ∂μ = ∫ z, (z : ℝ) ∂((μ.restrict B).map next) := by
        symm
        exact MeasureTheory.integral_map (μ := μ.restrict B)
          (hnext_meas.aemeasurable : AEMeasurable next (μ.restrict B))
          (f := fun z : NNReal ↦ (z : ℝ))
          (continuous_subtype_val : Continuous fun z : NNReal ↦ (z : ℝ)).aestronglyMeasurable
    _ = ∫ z, (z : ℝ) ∂((κ t) ∘ₘ ν) := by rw [hrestrict]
    _ = ∫ p : NNReal × NNReal, (p.2 : ℝ) ∂(ν ⊗ₘ κ t) := by
          rw [← Measure.snd_compProd ν (κ t)]
          change ∫ z, (z : ℝ) ∂(Measure.map Prod.snd (ν ⊗ₘ κ t)) = _
          exact MeasureTheory.integral_map (μ := ν ⊗ₘ κ t)
            (measurable_snd.aemeasurable : AEMeasurable Prod.snd (ν ⊗ₘ κ t))
            (f := fun z : NNReal ↦ (z : ℝ))
            (continuous_subtype_val : Continuous fun z : NNReal ↦ (z : ℝ)).aestronglyMeasurable
    _ = ∫ y, ∫ z, (z : ℝ) ∂κ t y ∂ν := by
          simpa using (MeasureTheory.Measure.integral_compProd (μ := ν) (κ := κ t) hprod_int)
    _ = ∫ y, (y : ℝ) ∂ν := by
          refine MeasureTheory.integral_congr_ae ?_
          exact Filter.Eventually.of_forall fun y ↦ branchingDiffusionKernelIntegral_id hY hκ t y
    _ = ∫ ω in B, (H ω : ℝ) ∂μ := by
          exact MeasureTheory.integral_map (μ := μ.restrict B)
            (hH_meas.aemeasurable : AEMeasurable H (μ.restrict B))
            (f := fun z : NNReal ↦ (z : ℝ))
            (continuous_subtype_val : Continuous fun z : NNReal ↦ (z : ℝ)).aestronglyMeasurable

/-- The conditional expectation of the future real coordinate given the generated history
is the present coordinate, almost surely. -/
private lemma branchingDiffusion_condExp_coordinate_ae_eq_present
    (hY : IsMarkovProcessRealization κ P Y) (hκ : HasFellerBranchingLaplaceRows κ)
    (x s t : NNReal) :
    (P x : Measure Ω)[fun ω ↦ (Y (s + t) ω : ℝ) | generatedFiltrationSpace Y s] =ᵐ[
        (P x : Measure Ω)]
      fun ω ↦ (Y s ω : ℝ) := by
  let μ : Measure Ω := (P x : Measure Ω)
  let next : Ω → ℝ := fun ω ↦ (Y (s + t) ω : ℝ)
  let present : Ω → ℝ := fun ω ↦ (Y s ω : ℝ)
  have hgenerated_le : generatedFiltrationSpace Y s ≤ ‹MeasurableSpace Ω› := by
    exact generatedFiltrationSpace_le_ambient Y hY.measurable_process s
  have hnext_int : Integrable next μ := by
    simpa [μ, next] using branchingDiffusion_integrable hY hκ x (s + t)
  have hpresent_int : Integrable present μ := by
    simpa [μ, present] using branchingDiffusion_integrable hY hκ x s
  have hpresentState_meas :
      Measurable[generatedFiltrationSpace Y s] (Y s) := by
    exact Measurable.of_comap_le (present_le_generatedFiltrationSpace Y s)
  have hpresent_meas :
      Measurable[generatedFiltrationSpace Y s] present := by
    -- Proof comment: composing the present `NNReal` coordinate with the continuous coercion
    -- `NNReal → ℝ` preserves history measurability.
    change Measurable[generatedFiltrationSpace Y s] (fun ω ↦ ((Y s ω : NNReal) : ℝ))
    exact
      (continuous_subtype_val : Continuous fun z : NNReal ↦ (z : ℝ)).measurable.comp
        hpresentState_meas
  -- Set-integral uniqueness identifies the conditional expectation on the generated history.
  refine
    (MeasureTheory.ae_eq_condExp_of_forall_setIntegral_eq hgenerated_le hnext_int
      (fun B _ _ ↦ hpresent_int.integrableOn)
      (fun B hB _ ↦ ?_) hpresent_meas.aestronglyMeasurable).symm
  -- Proof comment: the restricted-law identity from
  -- `branchingDiffusion_historySetIntegral_futureCoordinate_eq_present` supplies the required
  -- set-integral equality on every history event.
  simpa [μ, next, present] using
    (branchingDiffusion_historySetIntegral_futureCoordinate_eq_present hY hκ x s t hB).symm

/-- For a realization of the Feller branching semigroup, the real-valued coordinate process is
a martingale in the natural filtration of `Y` under each initial law `P x`. -/
theorem branchingDiffusion_martingale
    (hY : IsMarkovProcessRealization κ P Y) (hκ : HasFellerBranchingLaplaceRows κ)
    (x : NNReal) :
    Martingale (fun t ω ↦ (Y t ω : ℝ))
      (Filtration.natural Y
        hY.stronglyMeasurable)
      (P x : Measure Ω) := by
  let hStrongY :
      StronglyAdapted
        (Filtration.natural Y hY.stronglyMeasurable)
        Y :=
    Filtration.stronglyAdapted_natural (u := Y) (hum := hY.stronglyMeasurable)
  have hStrongReal :
      StronglyAdapted
        (Filtration.natural Y hY.stronglyMeasurable)
        (fun t ω ↦ (Y t ω : ℝ)) := by
    intro t
    -- Proof comment: composing the natural-filtration measurable coordinate with the continuous
    -- coercion `NNReal → ℝ` keeps strong measurability.
    exact
      StronglyMeasurable.comp_measurable
        ((continuous_subtype_val : Continuous fun y : NNReal ↦ (y : ℝ)).stronglyMeasurable)
        (hStrongY t).measurable
  refine ⟨hStrongReal, ?_⟩
  intro s t hst
  obtain ⟨u, hu⟩ := exists_add_of_le hst
  have hgen :
      (P x : Measure Ω)[fun ω ↦ (Y t ω : ℝ) | generatedFiltrationSpace Y s] =ᵐ[
          (P x : Measure Ω)]
        fun ω ↦ (Y s ω : ℝ) := by
    -- Proof comment: rewrite `t` as `s + u` and apply the generated-history conditional
    -- expectation formula.
    simpa [hu, add_comm, add_left_comm, add_assoc] using
      branchingDiffusion_condExp_coordinate_ae_eq_present hY hκ x s u
  -- Proof comment: the generated filtration agrees with the natural filtration for
  -- this measurable process, so the generated-history identity is exactly the martingale clause.
  have hfiltration := congrArg (fun f : Filtration NNReal _ ↦ f s)
    (generatedFiltration_eq_natural Y hY.stronglyMeasurable)
  rw [generatedFiltration_apply] at hfiltration
  rwa [← hfiltration]

end ProbabilityTheory

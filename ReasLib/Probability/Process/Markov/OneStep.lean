/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Process.Markov.Realization
public import ReasLib.Probability.Kernel.MeasureComp
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Integral

/-!
# From one-step Markov laws to kernel powers

A one-step conditional law on the generated history gives a recursion
for the law at later times restricted to a history event. Iterating
this recursion yields the conditional transition law given the history
and the marginal law started at each state, both expressed using powers
of the one-step kernel.

For a realized chain, these identities also turn integrals over history
events into kernel averages. When the event fixes the current state, the
mass of its intersection with a future state event factors into the
history mass and the transition probability from that state.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapters 17–18.
-/

public section

open MeasureTheory
open scoped ENNReal ProbabilityTheory

noncomputable section

namespace ProbabilityTheory

variable {E : Type*} [MeasurableSpace E]
variable {Ω : Type*} [MeasurableSpace Ω]

/-- A real observable of bounded range sampled along a coordinatewise measurable process
on a discrete measurable state space is integrable under each starting probability law. -/
private lemma integrable_comp_process_of_boundedRange [DiscreteMeasurableSpace E]
    {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E} {f : E → ℝ}
    (hX_meas : ∀ n : ℕ, Measurable (X n))
    (hf_bdd : Bornology.IsBounded (Set.range f)) (x : E) :
    ∀ n, Integrable (fun ω ↦ f (X n ω)) (P x : Measure Ω) := by
  intro n
  obtain ⟨R, hR⟩ := hf_bdd.exists_norm_le
  refine Integrable.of_bound
    ((Measurable.of_discrete.comp (hX_meas n)).aestronglyMeasurable) R ?_
  exact ae_of_all _ fun ω ↦ hR (f (X n ω)) ⟨X n ω, rfl⟩

/-- Evaluating a kernel composition against a restricted pushforward is
the same as integrating the kernel row over the restricted source event. -/
private lemma kernelComp_restrictMap_real_eq_setIntegral
    (κ : Kernel E E) [IsMarkovKernel κ]
    (μ : Measure Ω) [IsFiniteMeasure μ] {Y : Ω → E} (hY : Measurable Y)
    {B : Set Ω} (_hB : MeasurableSet B) {A : Set E} (hA : MeasurableSet A) :
    ((κ ∘ₘ ((μ.restrict B).map Y)).real A) = ∫ ω in B, (κ (Y ω)).real A ∂μ := by
  let ν : Measure E := ((μ.restrict B).map Y)
  have hkernel_int :
      Integrable (fun y : E ↦ (κ y).real A) ν := by
    simpa [ν] using
      (ProbabilityTheory.Kernel.IsMarkovKernel.integrable
        (μ := ν) (κ := κ) hA)
  have hkernel_nonneg :
      0 ≤ᵐ[ν] fun y : E ↦ (κ y).real A :=
    Filter.Eventually.of_forall fun _ ↦ MeasureTheory.measureReal_nonneg
  have hcomp_real :
      ((κ ∘ₘ ν).real A) = ∫ y, (κ y).real A ∂ν := by
    rw [MeasureTheory.measureReal_def, Measure.bind_kernel_apply ν κ hA]
    have hlintegral :
        ∫⁻ y, κ y A ∂ν = ENNReal.ofReal (∫ y, (κ y).real A ∂ν) := by
      calc
        ∫⁻ y, κ y A ∂ν = ∫⁻ y, ENNReal.ofReal ((κ y).real A) ∂ν := by
            refine lintegral_congr_ae ?_
            filter_upwards with y
            rw [MeasureTheory.measureReal_def, ENNReal.ofReal_toReal]
            exact measure_ne_top _ _
        _ = ENNReal.ofReal (∫ y, (κ y).real A ∂ν) := by
            symm
            exact MeasureTheory.ofReal_integral_eq_lintegral_ofReal
              hkernel_int hkernel_nonneg
    rw [hlintegral, ENNReal.toReal_ofReal]
    exact integral_nonneg_of_ae hkernel_nonneg
  have hmap_real :
      ∫ y, (κ y).real A ∂ν = ∫ ω in B, (κ (Y ω)).real A ∂μ := by
    change ∫ y, (κ y).real A ∂((μ.restrict B).map Y) = ∫ ω, (κ (Y ω)).real A ∂(μ.restrict B)
    rw [MeasureTheory.integral_map hY.aemeasurable hkernel_int.aestronglyMeasurable]
  calc
    ((κ ∘ₘ ((μ.restrict B).map Y)).real A) = ∫ y, (κ y).real A ∂ν := by
        simpa [ν] using hcomp_real
    _ = ∫ ω in B, (κ (Y ω)).real A ∂μ := by
        simpa [ν] using hmap_real

/-- On a history event from time `s`, the restricted law of the next
state is obtained by composing the restricted current-state law with `κ₁`. -/
lemma restrictMap_succ_eq_kernelComp_of_oneStep
    (κ₁ : Kernel E E) [IsMarkovKernel κ₁]
    (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E)
    (hmeas : ∀ n : ℕ, Measurable (X n))
    (hstep :
      ∀ x : E, ∀ ⦃A : Set E⦄, MeasurableSet A → ∀ s : ℕ,
        (P x)⟦X (s + 1) ⁻¹' A | generatedFiltrationSpace X s⟧ =ᵐ[(P x : Measure Ω)]
          fun ω ↦ (κ₁ (X s ω)).real A)
    (x : E) (s : ℕ) {B : Set Ω} (hB : MeasurableSet[generatedFiltrationSpace X s] B) :
    (((P x : Measure Ω).restrict B).map (X (s + 1))) =
      κ₁ ∘ₘ (((P x : Measure Ω).restrict B).map (X s)) := by
  let μ : Measure Ω := (P x : Measure Ω)
  have hgenerated_le : generatedFiltrationSpace X s ≤ ‹MeasurableSpace Ω› := by
    exact ProbabilityTheory.generatedFiltrationSpace_le_ambient X hmeas s
  have hB_ambient : MeasurableSet B := hgenerated_le B hB
  refine Measure.ext fun A hA ↦ ?_
  let futureEvent : Set Ω := X (s + 1) ⁻¹' A
  have hfuture_meas : MeasurableSet futureEvent := by
    simpa [futureEvent] using (hmeas (s + 1)) hA
  have hleft_real :
      ((((μ.restrict B).map (X (s + 1))).real A)) =
        ∫ ω in B, (κ₁ (X s ω)).real A ∂μ := by
    have hIndicatorInt :
        Integrable (Set.indicator futureEvent (fun _ ↦ (1 : ℝ))) μ :=
      (integrable_const (1 : ℝ)).indicator hfuture_meas
    have hmarkov :
        μ⟦futureEvent | generatedFiltrationSpace X s⟧ =ᵐ[μ]
          fun ω ↦ (κ₁ (X s ω)).real A := by
      simpa [futureEvent] using hstep x hA s
    have hmass :
        μ.real (B ∩ futureEvent) =
          ∫ ω in B, (κ₁ (X s ω)).real A ∂μ := by
      calc
        μ.real (B ∩ futureEvent)
            = ∫ ω in B, (μ⟦futureEvent | generatedFiltrationSpace X s⟧) ω ∂μ := by
                rw [MeasureTheory.setIntegral_condExp hgenerated_le hIndicatorInt hB,
                  ← MeasureTheory.integral_indicator hB_ambient]
                simpa [futureEvent, Set.indicator_indicator, Set.inter_assoc,
                  Set.inter_left_comm, Set.inter_comm, smul_eq_mul] using
                  (MeasureTheory.integral_indicator_const (μ := μ) (1 : ℝ)
                    (hB_ambient.inter hfuture_meas)).symm
        _ = ∫ ω in B, (κ₁ (X s ω)).real A ∂μ := by
              exact MeasureTheory.integral_congr_ae hmarkov.restrict
    calc
      (((μ.restrict B).map (X (s + 1))).real A)
          = (μ.restrict B).real futureEvent := by
              simpa [futureEvent] using
                MeasureTheory.map_measureReal_apply
                  (μ := μ.restrict B) (f := X (s + 1)) (hmeas (s + 1)) hA
      _ = μ.real (futureEvent ∩ B) := by
            simpa [futureEvent] using
              (MeasureTheory.measureReal_restrict_apply (μ := μ) (s := B)
                (t := futureEvent) hfuture_meas)
      _ = ∫ ω in B, (κ₁ (X s ω)).real A ∂μ := by
            simpa [futureEvent, Set.inter_comm] using hmass
  have hright_real :
      ((κ₁ ∘ₘ (((μ.restrict B).map (X s)))).real A) =
        ∫ ω in B, (κ₁ (X s ω)).real A ∂μ := by
    exact kernelComp_restrictMap_real_eq_setIntegral
      (κ := κ₁) (μ := μ) (hY := hmeas s) hB_ambient hA
  -- Proof comment: compare the two restricted next-step laws on every measurable state set.
  exact
    (MeasureTheory.measureReal_eq_measureReal_iff
      (μ := ((μ.restrict B).map (X (s + 1))))
      (ν := κ₁ ∘ₘ (((μ.restrict B).map (X s))))
      (s := A) (t := A)).mp
      (hleft_real.trans hright_real.symm)

/-- On a natural history event at time `n`, the restricted successor law of a Markov
realization is the time-one kernel composed with the restricted current-state law. -/
lemma IsMarkovProcessRealization.restrictMap_succ_eq_kernelComp
    {κ : ℕ → Kernel E E} {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
    (hReal : IsMarkovProcessRealization κ P X)
    (x : E) (n : ℕ) {s : Set Ω} (hs : MeasurableSet[processFiltration X n] s) :
    ((P x : Measure Ω).restrict s).map (X (n + 1)) =
      κ 1 ∘ₘ (((P x : Measure Ω).restrict s).map (X n)) := by
  have hle : processFiltration X n ≤ generatedFiltrationSpace X n := by
    rw [processFiltration_apply]
    exact inf_le_right
  refine @restrictMap_succ_eq_kernelComp_of_oneStep E _ Ω _
    (κ 1) (hReal.semigroup.isMarkovKernel 1) P X hReal.measurable_process
    (fun y A hA k ↦ ?_) x n s (hle s hs)
  simpa only [Nat.one_add] using hReal.markov_property y (A := A) hA k 1

/-- On a natural history event, the set integral of an integrable successor observable
equals the set integral of its time-one kernel average evaluated at the current state. -/
lemma IsMarkovProcessRealization.setIntegral_succ_eq_kernelIntegral
    {κ : ℕ → Kernel E E} {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
    (hReal : IsMarkovProcessRealization κ P X)
    (x : E) (n : ℕ) {s : Set Ω} (hs : MeasurableSet[processFiltration X n] s)
    {f : E → ℝ} (hf : Measurable f)
    (hint : Integrable (fun ω ↦ f (X (n + 1) ω)) (P x : Measure Ω)) :
    ∫ ω in s, f (X (n + 1) ω) ∂(P x : Measure Ω) =
      ∫ ω in s, (∫ y, f y ∂κ 1 (X n ω)) ∂(P x : Measure Ω) := by
  let μ : Measure Ω := (P x : Measure Ω).restrict s
  let ν : Measure E := μ.map (X n)
  have hsucc : Integrable f (μ.map (X (n + 1))) :=
    (integrable_map_measure hf.aestronglyMeasurable
      (hReal.measurable_process (n + 1)).aemeasurable).2 hint.restrict
  have hMarkov : IsMarkovKernel (κ 1) := hReal.semigroup.isMarkovKernel 1
  have hlaw : μ.map (X (n + 1)) = (κ 1 ∘ₖ Kernel.const Unit ν) () :=
    (hReal.restrictMap_succ_eq_kernelComp x n hs).trans
      Measure.comp_eq_comp_const_apply
  have hcomp : Integrable f ((κ 1 ∘ₖ Kernel.const Unit ν) ()) := hlaw ▸ hsucc
  calc
    ∫ ω, f (X (n + 1) ω) ∂μ = ∫ y, f y ∂(μ.map (X (n + 1))) :=
      (integral_map (hReal.measurable_process (n + 1)).aemeasurable
        hsucc.aestronglyMeasurable).symm
    _ = ∫ y, f y ∂((κ 1 ∘ₖ Kernel.const Unit ν) ()) := by rw [hlaw]
    _ = ∫ z, (∫ y, f y ∂κ 1 z) ∂ν := Kernel.integral_comp hcomp
    _ = ∫ ω, (∫ y, f y ∂κ 1 (X n ω)) ∂μ :=
      integral_map (hReal.measurable_process n).aemeasurable
        hcomp.integral_comp.aestronglyMeasurable

/-- Every restricted future marginal at time `s + t` is obtained by
applying the `t`-step kernel power to the restricted law at time `s`. -/
lemma restrictMap_add_eq_kernelPowComp
    (κ₁ : Kernel E E) [IsMarkovKernel κ₁]
    (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E)
    (hmeas : ∀ n : ℕ, Measurable (X n))
    (hstep :
      ∀ x : E, ∀ ⦃A : Set E⦄, MeasurableSet A → ∀ s : ℕ,
        (P x)⟦X (s + 1) ⁻¹' A | generatedFiltrationSpace X s⟧ =ᵐ[(P x : Measure Ω)]
          fun ω ↦ (κ₁ (X s ω)).real A)
    (x : E) (s t : ℕ) {B : Set Ω} (hB : MeasurableSet[generatedFiltrationSpace X s] B) :
    (((P x : Measure Ω).restrict B).map (X (s + t))) =
      (κ₁ ^ t) ∘ₘ (((P x : Measure Ω).restrict B).map (X s)) := by
  induction t with
  | zero =>
      -- Proof comment: the zero-step future law is the restricted present law.
      rw [Nat.add_zero, pow_zero]
      exact (Measure.id_comp (μ := (((P x : Measure Ω).restrict B).map (X s)))).symm
  | succ t ih =>
      have hB_big : MeasurableSet[generatedFiltrationSpace X (s + t)] B := by
        exact
          (generatedFiltrationSpace_mono X (Nat.le_add_right s t)) B hB
      -- Proof comment: first advance one step from time `s + t`, then substitute the induction
      -- hypothesis and fold the two kernel compositions into the next power.
      calc
        (((P x : Measure Ω).restrict B).map (X (s + t.succ)))
            = (((P x : Measure Ω).restrict B).map (X ((s + t) + 1))) := by
                simp [Nat.add_assoc]
        _ = κ₁ ∘ₘ (((P x : Measure Ω).restrict B).map (X (s + t))) := by
              exact
                restrictMap_succ_eq_kernelComp_of_oneStep
                  (κ₁ := κ₁) (P := P) (X := X) hmeas hstep x (s + t) hB_big
        _ = κ₁ ∘ₘ ((κ₁ ^ t) ∘ₘ (((P x : Measure Ω).restrict B).map (X s))) := by
              rw [ih]
        _ = (κ₁ ∘ₖ (κ₁ ^ t)) ∘ₘ (((P x : Measure Ω).restrict B).map (X s)) := by
              rw [Measure.comp_assoc]
        _ = (κ₁ ^ t.succ) ∘ₘ (((P x : Measure Ω).restrict B).map (X s)) := by
              have hpow : κ₁ ∘ₖ (κ₁ ^ t) = κ₁ ^ t.succ := by
                simpa [pow_one, Nat.add_comm] using (Kernel.pow_add κ₁ 1 t).symm
              rw [hpow]

/-- Under the one-step conditional law, integrating the `t`-step transition probability
from the state at time `s` over a history event gives the mass of that event intersected
with the target event at time `t + s`. -/
lemma kernelPow_setIntegral_eq_on_history
    (κ₁ : Kernel E E) [IsMarkovKernel κ₁]
    (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E)
    (hmeas : ∀ n : ℕ, Measurable (X n))
    (hstep :
      ∀ x : E, ∀ ⦃A : Set E⦄, MeasurableSet A → ∀ s : ℕ,
        (P x)⟦X (s + 1) ⁻¹' A | generatedFiltrationSpace X s⟧ =ᵐ[(P x : Measure Ω)]
          fun ω ↦ (κ₁ (X s ω)).real A)
    (x : E) {A : Set E} (hA : MeasurableSet A) (s t : ℕ)
    {B : Set Ω} (hB : MeasurableSet[generatedFiltrationSpace X s] B) :
    ∫ ω in B, ((κ₁ ^ t) (X s ω)).real A ∂(P x : Measure Ω) =
      ∫ ω in B, Set.indicator (X (t + s) ⁻¹' A) (fun _ ↦ (1 : ℝ)) ω ∂(P x : Measure Ω) := by
  let μ : Measure Ω := (P x : Measure Ω)
  have hB_ambient : MeasurableSet B :=
    (ProbabilityTheory.generatedFiltrationSpace_le_ambient X hmeas s) B hB
  have hfuture_meas : MeasurableSet (X (t + s) ⁻¹' A) := by
    simpa using (hmeas (t + s)) hA
  have hrestrict_real :
      (((μ.restrict B).map (X (t + s))).real A) =
        ∫ ω in B, Set.indicator (X (t + s) ⁻¹' A) (fun _ ↦ (1 : ℝ)) ω ∂μ := by
    -- Proof comment: rewrite the restricted pushforward mass as the mass of the restricted future
    -- event, then identify that mass with the corresponding set integral.
    calc
      (((μ.restrict B).map (X (t + s))).real A)
          = (μ.restrict B).real (X (t + s) ⁻¹' A) := by
              simpa using
                MeasureTheory.map_measureReal_apply
                  (μ := μ.restrict B) (f := X (t + s)) (hmeas (t + s)) hA
      _ = μ.real ((X (t + s) ⁻¹' A) ∩ B) := by
            simpa using
              (MeasureTheory.measureReal_restrict_apply (μ := μ) (s := B)
                (t := X (t + s) ⁻¹' A) hfuture_meas)
      _ = ∫ ω in B, Set.indicator (X (t + s) ⁻¹' A) (fun _ ↦ (1 : ℝ)) ω ∂μ := by
            rw [← MeasureTheory.integral_indicator hB_ambient]
            simpa [Set.indicator_indicator, Set.inter_assoc, Set.inter_left_comm,
              Set.inter_comm, smul_eq_mul] using
              (MeasureTheory.integral_indicator_const (μ := μ) (1 : ℝ)
                (hB_ambient.inter hfuture_meas)).symm
  have hkernel_real :
      (((κ₁ ^ t) ∘ₘ ((μ.restrict B).map (X s))).real A) =
        ∫ ω in B, ((κ₁ ^ t) (X s ω)).real A ∂μ := by
    -- Proof comment: evaluate the kernel composition on `A` by integrating the `t`-step row over
    -- the restricted present-state law.
    exact
      kernelComp_restrictMap_real_eq_setIntegral
        (κ := κ₁ ^ t) (μ := μ) (hY := hmeas s) hB_ambient hA
  have hrestrict_eq :
      (((μ.restrict B).map (X (t + s))).real A) =
        (((κ₁ ^ t) ∘ₘ ((μ.restrict B).map (X s))).real A) := by
    -- Proof comment: this is the already-proved restricted-law recursion specialized to the set
    -- `A` by taking real masses on both sides.
    simpa [μ, Nat.add_comm] using
      congrArg (fun ν : Measure E => ν.real A)
        (restrictMap_add_eq_kernelPowComp
          (κ₁ := κ₁) (P := P) (X := X) hmeas hstep x s t hB)
  -- Proof comment: combine the restricted-law identity with the two normal forms needed by the
  -- conditional-expectation uniqueness theorem.
  calc
    ∫ ω in B, ((κ₁ ^ t) (X s ω)).real A ∂μ
        = (((κ₁ ^ t) ∘ₘ ((μ.restrict B).map (X s))).real A) := hkernel_real.symm
    _ = (((μ.restrict B).map (X (t + s))).real A) := hrestrict_eq.symm
    _ = ∫ ω in B, Set.indicator (X (t + s) ⁻¹' A) (fun _ ↦ (1 : ℝ)) ω ∂μ := hrestrict_real

/-- The one-step conditional law upgrades to the full arbitrary-gap
Markov property with transition kernel `κ₁ ^ t`. -/
lemma markovProperty_eq_kernelPow_of_oneStep
    (κ₁ : Kernel E E) [IsMarkovKernel κ₁]
    (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E)
    (hmeas : ∀ n : ℕ, Measurable (X n))
    (hstep :
      ∀ x : E, ∀ ⦃A : Set E⦄, MeasurableSet A → ∀ s : ℕ,
        (P x)⟦X (s + 1) ⁻¹' A | generatedFiltrationSpace X s⟧ =ᵐ[(P x : Measure Ω)]
          fun ω ↦ (κ₁ (X s ω)).real A)
    (x : E) {A : Set E} (hA : MeasurableSet A) (s t : ℕ) :
    (P x)⟦X (t + s) ⁻¹' A | generatedFiltrationSpace X s⟧ =ᵐ[(P x : Measure Ω)]
      fun ω ↦ ((κ₁ ^ t) (X s ω)).real A := by
  let μ : Measure Ω := (P x : Measure Ω)
  let futureEvent : Set Ω := X (t + s) ⁻¹' A
  let g : Ω → ℝ := fun ω ↦ ((κ₁ ^ t) (X s ω)).real A
  have hgenerated_le : generatedFiltrationSpace X s ≤ ‹MeasurableSpace Ω› := by
    exact ProbabilityTheory.generatedFiltrationSpace_le_ambient X hmeas s
  have hfuture_meas : MeasurableSet futureEvent := by
    simpa [futureEvent] using (hmeas (t + s)) hA
  have hIndicatorInt : Integrable (Set.indicator futureEvent (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hfuture_meas
  have hstate :
      Measurable[generatedFiltrationSpace X s] (fun ω ↦ X s ω) := by
    exact Measurable.of_comap_le (ProbabilityTheory.present_le_generatedFiltrationSpace X s)
  have hg_meas :
      AEStronglyMeasurable[generatedFiltrationSpace X s] g μ := by
    -- Proof comment: the candidate depends only on the present state `X s`, so it is measurable
    -- with respect to the history sigma-algebra at time `s`.
    exact (((Kernel.measurable_coe (κ₁ ^ t) hA).ennreal_toReal).comp hstate).aestronglyMeasurable
  have hg_int_row : Integrable (fun y : E ↦ ((κ₁ ^ t) y).real A) (μ.map (X s)) := by
    simpa using
      (ProbabilityTheory.Kernel.IsMarkovKernel.integrable
        (μ := μ.map (X s)) (κ := κ₁ ^ t) hA)
  have hg_int : Integrable g μ := by
    -- Proof comment: pull the integrability of the kernel row back along the measurable present
    -- state map.
    exact hg_int_row.comp_measurable (hmeas s)
  refine
    (MeasureTheory.ae_eq_condExp_of_forall_setIntegral_eq hgenerated_le hIndicatorInt
      (fun B _ _ ↦ hg_int.integrableOn)
      (fun B hB _ ↦ ?_) hg_meas).symm
  -- Proof comment: the restricted-law recursion already proves equality of the two test-set
  -- integrals on every history event.
  simpa [futureEvent, g, Function.comp_apply] using
    (kernelPow_setIntegral_eq_on_history
      (κ₁ := κ₁) (P := P) (X := X) hmeas hstep x hA s t hB)

/-- The one-step conditional law determines every time-`n` marginal as
the `n`-fold kernel power applied to the starting state. -/
lemma map_eq_kernelPow_of_oneStep
    (κ₁ : Kernel E E) [IsMarkovKernel κ₁]
    (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E)
    (hmeas : ∀ n : ℕ, Measurable (X n))
    (hstart : ∀ x : E, (P x : Measure Ω).map (X 0) = Measure.dirac x)
    (hstep :
      ∀ x : E, ∀ ⦃A : Set E⦄, MeasurableSet A → ∀ s : ℕ,
        (P x)⟦X (s + 1) ⁻¹' A | generatedFiltrationSpace X s⟧ =ᵐ[(P x : Measure Ω)]
          fun ω ↦ (κ₁ (X s ω)).real A) :
    ∀ x : E, ∀ n : ℕ, (P x : Measure Ω).map (X n) = (κ₁ ^ n) x := by
  intro x n
  have h := restrictMap_add_eq_kernelPowComp κ₁ P X hmeas hstep x 0 n
    (B := Set.univ) MeasurableSet.univ
  rw [Nat.zero_add, Measure.restrict_univ, hstart x] at h
  exact h.trans (Measure.dirac_bind (Kernel.measurable (κ₁ ^ n)) x)

/-- A measurable discrete-time process with Dirac initial laws and one-step conditional law
`κ₁` given its generated history realizes the Markov semigroup of powers of `κ₁`. -/
theorem isMarkovProcessRealization_of_oneStepKernel
    (κ₁ : Kernel E E) [IsMarkovKernel κ₁]
    (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E)
    (hmeas : ∀ n : ℕ, Measurable (X n))
    (hstart : ∀ x : E, (P x : Measure Ω).map (X 0) = Measure.dirac x)
    (hstep :
      ∀ x : E, ∀ ⦃A : Set E⦄, MeasurableSet A → ∀ s : ℕ,
        (P x)⟦X (s + 1) ⁻¹' A | generatedFiltrationSpace X s⟧ =ᵐ[(P x : Measure Ω)]
          fun ω ↦ (κ₁ (X s ω)).real A) :
    IsMarkovProcessRealization (fun n : ℕ ↦ κ₁ ^ n) P X := by
  refine
    { semigroup := IsMarkovSemigroup.instKernelPowers κ₁
      measurable_process := hmeas
      initial_eq := hstart
      transition_eq := ?_
      markov_property := ?_ }
  · -- Apply the restricted-law recursion to the whole sample space.
    exact map_eq_kernelPow_of_oneStep (κ₁ := κ₁) (P := P) (X := X) hmeas hstart hstep
  · -- Proof comment: the arbitrary-gap Markov property is exactly the upgraded conditional-law
    -- lemma proved above.
    intro x A hA s t
    exact
      markovProperty_eq_kernelPow_of_oneStep
        (κ₁ := κ₁) (P := P) (X := X) hmeas hstep x hA s t

/-- On a history event `A` where the present state at time `n` is fixed at `y`, the
joint mass of `A` and a measurable target `B` at time `n + t` is the mass of `A`
times the `t`-step kernel mass of `B` from `y`. -/
lemma IsMarkovProcessRealization.measure_inter_eq_mul_of_state
    {κ : Kernel E E}
    {P : E → ProbabilityMeasure Ω}
    {X : ℕ → Ω → E}
    [IsMarkovProcessRealization (fun n ↦ κ ^ n) P X]
    (x y : E) (n t : ℕ) (A : Set Ω) {B : Set E}
    (hB : MeasurableSet B)
    (hA_meas : MeasurableSet A)
    (hA_measFiltration : MeasurableSet[generatedFiltrationSpace X n] A)
    (hA_state : ∀ ⦃ω : Ω⦄, ω ∈ A → X n ω = y) :
    (P x : Measure Ω) (A ∩ X (n + t) ⁻¹' B) =
      ((κ ^ t) y B) * (P x : Measure Ω) A := by
  let μ : Measure Ω := (P x : Measure Ω)
  let hReal : IsMarkovProcessRealization (fun n ↦ κ ^ n) P X := inferInstance
  have hκ : IsMarkovKernel κ := by
    simpa using hReal.semigroup.isMarkovKernel 1
  have hstep :
      ∀ x' : E, ∀ ⦃B : Set E⦄, MeasurableSet B → ∀ s : ℕ,
        (P x')⟦X (s + 1) ⁻¹' B | generatedFiltrationSpace X s⟧ =ᵐ[(P x' : Measure Ω)]
          fun ω ↦ (κ (X s ω)).real B := by
    intro x' B hB s
    -- Proof comment: specialize the owner Markov property to one step and simplify `^ 1`.
    simpa [Nat.add_comm] using hReal.markov_property x' (A := B) hB s 1
  have hfuture_meas : MeasurableSet (X (n + t) ⁻¹' B) := by
    exact (hReal.measurable_process (n + t)) hB
  have hslice_real :
      μ.real (A ∩ X (n + t) ⁻¹' B) =
        (((κ ^ t) y) B).toReal * μ.real A := by
    calc
      μ.real (A ∩ X (n + t) ⁻¹' B) =
          ∫ ω in A,
            Set.indicator (X (n + t) ⁻¹' B) (fun _ ↦ (1 : ℝ)) ω ∂μ := by
              rw [← MeasureTheory.integral_indicator hA_meas]
              -- Proof comment: rewrite the sliced future event as the restricted indicator on the
              -- history event `A`.
              simpa [Set.indicator_indicator, Set.inter_assoc, Set.inter_left_comm,
                Set.inter_comm, smul_eq_mul] using
                (MeasureTheory.integral_indicator_const (μ := μ) (1 : ℝ)
                  (hA_meas.inter hfuture_meas)).symm
      _ =
          ∫ ω in A, ((κ ^ t) (X n ω)).real B ∂μ := by
            symm
            -- Proof comment: the arbitrary-gap history bridge identifies the restricted future
            -- event with the `t`-step kernel mass from the present state.
            simpa [Nat.add_comm] using
              @kernelPow_setIntegral_eq_on_history _ _ _ _ κ hκ P X
                hReal.measurable_process hstep x (A := B)
                hB n t (B := A) hA_measFiltration
      _ = ∫ ω in A, ((κ ^ t) y).real B ∂μ := by
            -- Proof comment: on `A`, the time-`n` state is fixed, so the `t`-step row is constant.
            refine integral_congr_ae ?_
            filter_upwards [ae_restrict_mem hA_meas] with ω hω
            rw [hA_state hω]
      _ = (((κ ^ t) y) B).toReal * μ.real A := by
            rw [show ((κ ^ t) y).real B =
                (((κ ^ t) y) B).toReal by rfl]
            rw [MeasureTheory.setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm]
  have hslice_enn :
      μ (A ∩ X (n + t) ⁻¹' B) =
        ((κ ^ t) y B) * μ A := by
    refine
      (ENNReal.toReal_eq_toReal_iff'
        (measure_lt_top μ _).ne
        (ENNReal.mul_ne_top
          (by
            have hrow := (hReal.semigroup.isMarkovKernel t).isProbabilityMeasure y
            have hfinite : (κ ^ t) y B < ⊤ := calc
              (κ ^ t) y B ≤ (κ ^ t) y Set.univ := measure_mono (Set.subset_univ B)
              _ = 1 := hrow.measure_univ
              _ < ⊤ := ENNReal.one_lt_top
            exact hfinite.ne)
          (by exact (measure_lt_top μ A).ne))).mp ?_
    simpa [μ, Measure.real_def, ENNReal.toReal_mul, mul_comm] using hslice_real
  simpa [μ] using hslice_enn

end ProbabilityTheory

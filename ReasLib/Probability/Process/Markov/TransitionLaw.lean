/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Process.Markov
public import ReasLib.Probability.Process.Markov.Realization
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Integral
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
public import ReasLib.MeasureTheory.Measure.Measurability

/-!
# Transition kernels and finite-dimensional Markov laws

A prescribed transition law gives the one-time marginals and the
conditional probabilities of future state events given the natural
history. It implies the natural Markov property and gives a composition
formula for the future marginal restricted to a history event.

For nonnegative real times, the two-time joint law is the composition
product of the present marginal and the lag kernel. For an ordered
tuple of times, the same construction extends the prefix law using
the gap from its last time, allowing consecutive times to coincide.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapters 17 and 21.
-/

public section

open Filter MeasureTheory
open scoped BigOperators ProbabilityTheory Topology ENNReal

namespace ProbabilityTheory

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

/-- A process has the prescribed kernel transitions if its coordinates are measurable, its
one-time laws are the kernel rows, and future-state event probabilities given the generated
history are the lag kernel evaluated at the present state. -/
structure HasMarkovKernelTransitions {T E : Type*} [Preorder T] [Add T] [MeasurableSpace E]
    (κ : T → Kernel E E) (P : E → ProbabilityMeasure Ω) (Y : T → Ω → E) : Prop where
  /-- Every time slice of the realized process is measurable. -/
  measurable_process : ∀ t : T, Measurable (Y t)
  /-- The one-time marginal at time `t` started from `x` is the kernel row `κ t x`. -/
  transition_eq : ∀ x : E, ∀ t : T, (P x : Measure Ω).map (Y t) = κ t x
  /-- Given the history at time `s`, the probability of a future event at lag `t` is the
  kernel row at the present state. -/
  markov_property :
    ∀ x : E, ∀ ⦃A : Set E⦄, MeasurableSet A → ∀ s t : T,
      (P x)⟦Y (t + s) ⁻¹' A | generatedFiltrationSpace Y s⟧ =ᵐ[(P x : Measure Ω)]
        fun ω ↦ ((κ t) (Y s ω)).real A

/-- A Markov process realization has the prescribed coordinate measurability, one-time
marginals, and conditional event laws under its starting measures. -/
theorem IsMarkovProcessRealization.toKernelTransitions
    {T : Type*} [Preorder T] [AddMonoid T]
    {κ : T → Kernel E E} {P : E → ProbabilityMeasure Ω} {Y : T → Ω → E}
    (hY : IsMarkovProcessRealization κ P Y) : HasMarkovKernelTransitions κ P Y where
  measurable_process := hY.measurable_process
  transition_eq := hY.transition_eq
  markov_property := hY.markov_property

/-- Each prescribed transition kernel is Markov, since every row is a probability marginal. -/
theorem HasMarkovKernelTransitions.isMarkovKernel
    {T E : Type*} [Preorder T] [Add T] [MeasurableSpace E]
    {κ : T → Kernel E E} {P : E → ProbabilityMeasure Ω} {Y : T → Ω → E}
    (hY : HasMarkovKernelTransitions κ P Y) (t : T) : IsMarkovKernel (κ t) := by
  refine ⟨fun x ↦ ?_⟩
  rw [← hY.transition_eq x t]
  exact Measure.isProbabilityMeasure_map (hY.measurable_process t).aemeasurable

/-- The prescribed transition row from `x` at time `t`, bundled as a probability measure. -/
def HasMarkovKernelTransitions.rowProbabilityMeasure
    {T E : Type*} [Preorder T] [Add T] [MeasurableSpace E]
    {κ : T → Kernel E E} {P : E → ProbabilityMeasure Ω} {Y : T → Ω → E}
    (hY : HasMarkovKernelTransitions κ P Y) (t : T) (x : E) : ProbabilityMeasure E :=
  ⟨κ t x, (hY.isMarkovKernel t).isProbabilityMeasure x⟩

/-- The bundled transition row from `x` at time `t` is the pushforward of the starting law
`P x` along the time coordinate `Y t`. -/
theorem HasMarkovKernelTransitions.rowProbabilityMeasure_eq_map
    {T E : Type*} [Preorder T] [Add T] [MeasurableSpace E]
    {κ : T → Kernel E E} {P : E → ProbabilityMeasure Ω} {Y : T → Ω → E}
    (hY : HasMarkovKernelTransitions κ P Y) (t : T) (x : E) :
    hY.rowProbabilityMeasure t x = (P x).map (Y t) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  exact (hY.transition_eq x t).symm

/-- Prescribed kernel transitions imply the natural Markov property: the conditional probability
of each future event given the generated history agrees with that given the present state. -/
theorem HasMarkovKernelTransitions.hasNaturalMarkovProperty
    {κ : NNReal → Kernel E E}
    {P : E → ProbabilityMeasure Ω} {Y : NNReal → Ω → E}
    (hY : HasMarkovKernelTransitions κ P Y) (x : E) :
    HasNaturalMarkovProperty (P x : Measure Ω) Y := by
  refine ⟨hY.measurable_process, ?_⟩
  intro s t hst A hA
  let μ : Measure Ω := (P x : Measure Ω)
  let g : Ω → ℝ := fun ω ↦ ((κ (t - s)) (Y s ω)).real A
  have hsmall_le :
      MeasurableSpace.comap (Y s) inferInstance ≤ generatedFiltrationSpace Y s := by
    -- Proof comment: the present-state sigma-algebra is one of the generators of the history.
    exact _root_.ProbabilityTheory.present_le_generatedFiltrationSpace Y s
  have hlarge_le : generatedFiltrationSpace Y s ≤ ‹MeasurableSpace Ω› := by
    -- Proof comment: the realized process is coordinatewise measurable, so its generated history
    -- lives inside the ambient measurable space.
    exact _root_.ProbabilityTheory.generatedFiltrationSpace_le_ambient Y hY.measurable_process s
  have hg :
      AEStronglyMeasurable[MeasurableSpace.comap (Y s) inferInstance] g μ := by
    have hg_meas :
        Measurable[MeasurableSpace.comap (Y s) inferInstance] g := by
      -- Proof comment: kernel-row masses are measurable in the state argument, and `Y s` is
      -- measurable for its own pullback sigma-algebra.
      refine (((κ (t - s)).measurable_coe hA).ennreal_toReal).comp ?_
      exact Measurable.of_comap_le le_rfl
    exact hg_meas.aestronglyMeasurable
  have hg_int : Integrable g μ := by
    -- Proof comment: kernel-row masses lie in `[0, 1]`, so they are integrable under the
    -- probability law `μ`.
    refine Integrable.mono' (integrable_const (1 : ℝ))
      ((((κ (t - s)).measurable_coe hA).ennreal_toReal.comp
        (hY.measurable_process s)).aestronglyMeasurable) ?_
    filter_upwards with ω
    have hnonneg : 0 ≤ g ω := MeasureTheory.measureReal_nonneg
    have hle : g ω ≤ 1 :=
      @MeasureTheory.measureReal_le_one E _ _
        ⟨Or.inr ((hY.isMarkovKernel (t - s)).isProbabilityMeasure (Y s ω)).measure_univ⟩ A
    simpa [Real.norm_eq_abs, abs_of_nonneg hnonneg] using hle
  have hmarkov :
      μ⟦Y t ⁻¹' A | generatedFiltrationSpace Y s⟧ =ᵐ[μ] g := by
    -- Proof comment: rewrite `t` as `(t - s) + s` and apply the source-faithful event-level
    -- Markov field carried by the realization.
    simpa [μ, g, add_comm, add_left_comm, add_assoc, add_tsub_cancel_of_le hst] using
      hY.markov_property x hA s (t - s)
  have hdesc :
      μ⟦Y t ⁻¹' A | MeasurableSpace.comap (Y s) inferInstance⟧ =ᵐ[μ]
        μ⟦Y t ⁻¹' A | generatedFiltrationSpace Y s⟧ := by
    -- Proof comment: descend the conditional expectation from the whole history to the present
    -- state by the tower property and then identify the present-state conditional expectation
    -- with the already measurable kernel-row function `g`.
    calc
      μ⟦Y t ⁻¹' A | MeasurableSpace.comap (Y s) inferInstance⟧ =ᵐ[μ]
          μ[μ[((Y t ⁻¹' A).indicator fun _ ↦ (1 : ℝ)) | generatedFiltrationSpace Y s] |
            MeasurableSpace.comap (Y s) inferInstance] := by
              symm
              exact condExp_condExp_of_le hsmall_le hlarge_le
      _ =ᵐ[μ] μ[g | MeasurableSpace.comap (Y s) inferInstance] := by
            exact condExp_congr_ae hmarkov
      _ =ᵐ[μ] g := by
            exact condExp_of_aestronglyMeasurable' (hsmall_le.trans hlarge_le) hg hg_int
      _ =ᵐ[μ] μ⟦Y t ⁻¹' A | generatedFiltrationSpace Y s⟧ := hmarkov.symm
  exact hdesc.symm

/-- In a discrete-time Markov realization, the conditional probability of a future state
event given the generated history agrees almost surely with that given the present state,
under each starting law `P x`. -/
theorem IsMarkovProcessRealization.hasNaturalMarkovProperty
    {κ : ℕ → Kernel E E} {P : E → ProbabilityMeasure Ω} {Y : ℕ → Ω → E}
    (hY : IsMarkovProcessRealization κ P Y) (x : E) :
    HasNaturalMarkovProperty (P x : Measure Ω) Y := by
  refine ⟨hY.measurable_process, ?_⟩
  intro s t hst A hA
  let μ : Measure Ω := P x
  let g : Ω → ℝ := fun ω ↦ (κ (t - s) (Y s ω)).real A
  have hpast := generatedFiltrationSpace_le_ambient Y hY.measurable_process s
  have hpresent := present_le_generatedFiltrationSpace Y s
  have hrow : Measurable (fun y ↦ (κ (t - s) y).real A) :=
    ((κ (t - s)).measurable_coe hA).ennreal_toReal
  have hg : Measurable[MeasurableSpace.comap (Y s) inferInstance] g :=
    hrow.comp (comap_measurable (Y s))
  have hg_int : Integrable g μ := by
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (hrow.comp (hY.measurable_process s)).aestronglyMeasurable ?_
    filter_upwards with ω
    have hle : g ω ≤ 1 :=
      @MeasureTheory.measureReal_le_one E _ _
        ⟨Or.inr ((hY.semigroup.isMarkovKernel (t - s)).isProbabilityMeasure (Y s ω)).measure_univ⟩ A
    have hnonneg : 0 ≤ g ω := MeasureTheory.measureReal_nonneg
    change ‖g ω‖ ≤ 1
    rwa [Real.norm_of_nonneg hnonneg]
  have hmarkov :
      μ⟦Y t ⁻¹' A | generatedFiltrationSpace Y s⟧ =ᵐ[μ] g := by
    simpa [μ, g, Nat.sub_add_cancel hst] using hY.markov_property x hA s (t - s)
  refine hmarkov.trans ?_
  symm
  calc
    μ⟦Y t ⁻¹' A | MeasurableSpace.comap (Y s) inferInstance⟧ =ᵐ[μ]
        μ[μ⟦Y t ⁻¹' A | generatedFiltrationSpace Y s⟧ |
          MeasurableSpace.comap (Y s) inferInstance] :=
      (condExp_condExp_of_le hpresent hpast).symm
    _ =ᵐ[μ] μ[g | MeasurableSpace.comap (Y s) inferInstance] := condExp_congr_ae hmarkov
    _ =ᵐ[μ] g := condExp_of_aestronglyMeasurable' (hpresent.trans hpast) hg.aestronglyMeasurable hg_int

/-- A measurable event in the prefix tuple is measurable for the
generated filtration at the predecessor time. -/
private lemma nnrealPrefixTuple_preimage_measurable_generatedFiltration
    {α : Type*} [MeasurableSpace α] (X : NNReal → α → E)
    {m : ℕ} (times : Fin (m + 2) → NNReal) (htimes : Monotone times)
    {B : Set (Fin (m + 1) → E)} (hB : MeasurableSet B) :
    let prefixTimes : Fin (m + 1) → NNReal := fun i ↦ times i.castSucc
    let prefixTuple : α → Fin (m + 1) → E := fun ω i ↦ X (prefixTimes i) ω
    let sPrev : NNReal := prefixTimes (Fin.last m)
    MeasurableSet[generatedFiltrationSpace X sPrev] (prefixTuple ⁻¹' B) := by
  let prefixTimes : Fin (m + 1) → NNReal := fun i ↦ times i.castSucc
  let prefixTuple : α → Fin (m + 1) → E := fun ω i ↦ X (prefixTimes i) ω
  let sPrev : NNReal := prefixTimes (Fin.last m)
  have hprefixMeas :
      Measurable[generatedFiltrationSpace X sPrev] prefixTuple := by
    refine @Measurable.of_eval α (Fin (m + 1)) (fun _ ↦ E)
      (generatedFiltrationSpace X sPrev) (fun _ ↦ ‹MeasurableSpace E›) _ fun i ↦ ?_
    have hi : prefixTimes i ≤ sPrev :=
      htimes (Fin.castSucc_le_castSucc_iff.mpr i.le_last)
    exact Measurable.of_comap_le
      ((present_le_generatedFiltrationSpace X (prefixTimes i)).trans
        (generatedFiltrationSpace_mono X hi))
  -- Proof comment: measurability of the whole prefix tuple pulls measurable rectangle events back
  -- to predecessor-history events.
  simpa [prefixTuple] using hprefixMeas hB

/-- For a monotone tuple of times, the law of the prefix and final state is the prefix law
composed with the gap kernel evaluated at the last prefix state. Consecutive times may agree. -/
theorem HasMarkovKernelTransitions.orderedTupleLawSucc_eq_compProd
    {κ : NNReal → Kernel E E}
    {P : E → ProbabilityMeasure Ω} {Y : NNReal → Ω → E}
    (hY : HasMarkovKernelTransitions κ P Y) (x : E)
    {m : ℕ} (times : Fin (m + 2) → NNReal) (htimes : Monotone times) :
    let prefixTimes : Fin (m + 1) → NNReal := fun i ↦ times i.castSucc
    let prefixTuple : Ω → Fin (m + 1) → E := fun ω i ↦ Y (prefixTimes i) ω
    let sPrev : NNReal := prefixTimes (Fin.last m)
    let sLast : NNReal := times (Fin.last (m + 1))
    let gap : NNReal := sLast - sPrev
    let stepKernel : Kernel (Fin (m + 1) → E) E :=
      Kernel.comap (κ gap) (fun z ↦ z (Fin.last m)) (measurable_pi_apply (Fin.last m))
    ((P x : Measure Ω).map (fun ω ↦ (prefixTuple ω, Y sLast ω))) =
      ((P x : Measure Ω).map prefixTuple) ⊗ₘ stepKernel := by
  let μ : Measure Ω := (P x : Measure Ω)
  let prefixTimes : Fin (m + 1) → NNReal := fun i ↦ times i.castSucc
  let prefixTuple : Ω → Fin (m + 1) → E := fun ω i ↦ Y (prefixTimes i) ω
  let sPrev : NNReal := prefixTimes (Fin.last m)
  let sLast : NNReal := times (Fin.last (m + 1))
  let gap : NNReal := sLast - sPrev
  let lastPrefix : (Fin (m + 1) → E) → E := fun z ↦ z (Fin.last m)
  let stepKernel : Kernel (Fin (m + 1) → E) E :=
    Kernel.comap (κ gap) lastPrefix (measurable_pi_apply (Fin.last m))
  have hsPrevLast : sPrev ≤ sLast := by
    -- Proof comment: the predecessor time is one of the earlier coordinates of the ordered tuple.
    simpa [prefixTimes, sPrev, sLast] using
      htimes (Fin.le_last (Fin.castSucc (Fin.last m)))
  have hgap : sPrev + gap = sLast := by
    -- Proof comment: `gap` is defined as the difference between the last time and its
    -- predecessor, so adding it back recovers the terminal time.
    simpa [gap] using add_tsub_cancel_of_le hsPrevLast
  have hprefixTupleMeas : Measurable prefixTuple := by
    -- Proof comment: each prefix coordinate is one of the measurable process coordinates.
    exact Measurable.of_eval fun i ↦ hY.measurable_process (prefixTimes i)
  have hprefixLast :
      lastPrefix ∘ prefixTuple = Y sPrev := by
    -- Proof comment: the last coordinate of the prefix tuple is exactly the predecessor state.
    funext ω
    simp [lastPrefix, prefixTuple, prefixTimes, sPrev]
  refine Measure.ext_prod ?_
  intro B A hB hA
  let prefixEvent : Set Ω := prefixTuple ⁻¹' B
  let lastEvent : Set Ω := Y sLast ⁻¹' A
  have hprefixGenerated :
      MeasurableSet[generatedFiltrationSpace Y sPrev] prefixEvent := by
    -- Proof comment: measurable prefix-tuple events depend only on the predecessor history.
    simpa [prefixEvent, prefixTuple, prefixTimes, sPrev] using
      (nnrealPrefixTuple_preimage_measurable_generatedFiltration
        (X := Y) (times := times) htimes (B := B) hB)
  have hgenerated_le : generatedFiltrationSpace Y sPrev ≤ (inferInstance : MeasurableSpace Ω) := by
    -- Proof comment: every process coordinate is ambient measurable, so the generated history
    -- sigma-algebra sits inside the ambient one.
    exact
      _root_.ProbabilityTheory.generatedFiltrationSpace_le_ambient Y
        (hY.measurable_process) sPrev
  have hprefixEventMeas : MeasurableSet prefixEvent := hgenerated_le _ hprefixGenerated
  have hlastEventMeas : MeasurableSet lastEvent := by
    -- Proof comment: the final-state event is the preimage of a measurable state event.
    simpa [lastEvent] using
      (hY.measurable_process sLast) hA
  have hgap' : gap + sPrev = sLast := by
    -- Proof comment: the Markov-property API uses the future increment on the left.
    simpa [add_comm] using hgap
  have hmarkov :
      μ⟦lastEvent | generatedFiltrationSpace Y sPrev⟧ =ᵐ[μ]
        fun ω ↦ ((κ gap) (Y sPrev ω)).real A := by
    -- Proof comment: rewrite the terminal time as `sPrev + gap` and apply the realization-level
    -- Markov property at the last step.
    simpa [μ, lastEvent, sLast, hgap', add_comm, add_left_comm, add_assoc] using
      (hY.markov_property x hA sPrev gap)
  have hIndicatorInt :
      Integrable (Set.indicator lastEvent (fun _ ↦ (1 : ℝ))) μ := by
    -- Proof comment: indicators of measurable events are integrable under the probability law.
    exact (integrable_const (1 : ℝ)).indicator hlastEventMeas
  -- Local instance justification (proof-local temporary data): the finite-measure and integral lemmas for the split law infer kernel finiteness from the Markov proof of this comapped lag kernel.
  haveI : IsMarkovKernel stepKernel :=
    ⟨fun z ↦ (hY.isMarkovKernel gap).isProbabilityMeasure (lastPrefix z)⟩
  have hrealizedRect :
      (μ.map (fun ω ↦ (prefixTuple ω, Y sLast ω))).real (B ×ˢ A) =
        ∫ z in B, ((stepKernel z).real A) ∂(μ.map prefixTuple) := by
    have hrect :
        μ.real (prefixEvent ∩ lastEvent) =
          ∫ ω in prefixEvent, ((κ gap) (Y sPrev ω)).real A ∂μ := by
      -- Proof comment: integrate the last-step conditional expectation over the prefix-history
      -- event.
      calc
        μ.real (prefixEvent ∩ lastEvent)
            = ∫ ω in prefixEvent, (μ⟦lastEvent | generatedFiltrationSpace Y sPrev⟧) ω ∂μ := by
                rw [MeasureTheory.setIntegral_condExp hgenerated_le hIndicatorInt hprefixGenerated,
                  ← MeasureTheory.integral_indicator hprefixEventMeas]
                symm
                simpa [lastEvent, Set.indicator_indicator, Set.inter_assoc, Set.inter_left_comm,
                  Set.inter_comm, smul_eq_mul] using
                  MeasureTheory.integral_indicator_const (μ := μ) (1 : ℝ)
                    (hprefixEventMeas.inter hlastEventMeas)
        _ = ∫ ω in prefixEvent, ((κ gap) (Y sPrev ω)).real A ∂μ := by
              refine MeasureTheory.setIntegral_congr_ae hprefixEventMeas ?_
              exact hmarkov.mono fun _ hω _ ↦ hω
    have hstepInt :
        Integrable (fun z : Fin (m + 1) → E ↦ (stepKernel z).real A) (μ.map prefixTuple) := by
      -- Proof comment: the comapped last-step kernel is still Markov, so its rectangle masses are
      -- integrable against the prefix law.
      simpa [stepKernel] using
        (ProbabilityTheory.Kernel.IsMarkovKernel.integrable
          (μ := μ.map prefixTuple) (κ := stepKernel) hA)
    have hpush :
        ∫ z in B, (stepKernel z).real A ∂(μ.map prefixTuple) =
          ∫ ω in prefixEvent, ((κ gap) (Y sPrev ω)).real A ∂μ := by
      -- Proof comment: push the prefix-state integral back through the measurable prefix tuple.
      rw [← MeasureTheory.integral_indicator hB]
      change
        ∫ z, Set.indicator B (fun z : Fin (m + 1) → E ↦ (stepKernel z).real A) z
          ∂(μ.map prefixTuple) =
            ∫ ω in prefixEvent, ((κ gap) (Y sPrev ω)).real A ∂μ
      rw [MeasureTheory.integral_map hprefixTupleMeas.aemeasurable
        ((hstepInt.indicator hB).aestronglyMeasurable)]
      have hindicator :
          (fun ω ↦
            Set.indicator B (fun z : Fin (m + 1) → E ↦ (stepKernel z).real A)
              (prefixTuple ω)) =
            Set.indicator prefixEvent (fun ω ↦ ((κ gap) (Y sPrev ω)).real A) := by
        funext ω
        by_cases hω : prefixTuple ω ∈ B
        · have hlast_eval : lastPrefix (prefixTuple ω) = Y sPrev ω := by
            simpa [Function.comp_apply] using congrFun hprefixLast ω
          simp [prefixEvent, hω, stepKernel, hlast_eval]
        · simp [prefixEvent, hω, stepKernel]
      rw [hindicator, MeasureTheory.integral_indicator hprefixEventMeas]
    have hpairMeas : Measurable (fun ω ↦ (prefixTuple ω, Y sLast ω)) := by
      -- Proof comment: the realized split map is measurable coordinatewise.
      exact hprefixTupleMeas.prodMk <|
        hY.measurable_process sLast
    have hpre :
        (fun ω ↦ (prefixTuple ω, Y sLast ω)) ⁻¹' (B ×ˢ A) = prefixEvent ∩ lastEvent := by
      ext ω
      simp [prefixEvent, lastEvent]
    -- Proof comment: rewrite the realized rectangle as a concrete prefix/last event and then use
    -- the pushforward rectangle computation.
    calc
      (μ.map (fun ω ↦ (prefixTuple ω, Y sLast ω))).real (B ×ˢ A)
          = μ.real (prefixEvent ∩ lastEvent) := by
              rw [MeasureTheory.map_measureReal_apply hpairMeas (hB.prod hA), hpre]
      _ = ∫ ω in prefixEvent, ((κ gap) (Y sPrev ω)).real A ∂μ := hrect
      _ = ∫ z in B, (stepKernel z).real A ∂(μ.map prefixTuple) := hpush.symm
      _ = ∫ z in B, ((stepKernel z).real A) ∂((P x : Measure Ω).map prefixTuple) := by
            simp [μ]
  have hproductRect :
      (((μ.map prefixTuple) ⊗ₘ stepKernel).real (B ×ˢ A)) =
        ∫ z in B, ((stepKernel z).real A) ∂(μ.map prefixTuple) := by
    have hone :
        Integrable (fun _ : (Fin (m + 1) → E) × E ↦ (1 : ℝ))
          ((μ.map prefixTuple) ⊗ₘ stepKernel) := by
      simp
    calc
      (((μ.map prefixTuple) ⊗ₘ stepKernel).real (B ×ˢ A))
          = ∫ z in B ×ˢ A, (1 : ℝ) ∂((μ.map prefixTuple) ⊗ₘ stepKernel) := by
              symm
              exact MeasureTheory.setIntegral_one_eq_measureReal
      _ = ∫ z in B, ∫ y in A, (1 : ℝ) ∂(stepKernel z) ∂(μ.map prefixTuple) := by
            exact
              MeasureTheory.Measure.setIntegral_compProd hB hA hone.integrableOn
      _ = ∫ z in B, ((stepKernel z).real A) ∂(μ.map prefixTuple) := by
            refine integral_congr_ae <| Filter.Eventually.of_forall fun z ↦ ?_
            simp
  have hreal :
      (μ.map (fun ω ↦ (prefixTuple ω, Y sLast ω))).real (B ×ˢ A) =
        (((μ.map prefixTuple) ⊗ₘ stepKernel).real (B ×ˢ A)) := by
    exact hrealizedRect.trans hproductRect.symm
  simpa [μ, prefixTuple, prefixTimes, sPrev, sLast, gap, stepKernel] using
    (MeasureTheory.measureReal_eq_measureReal_iff
      (μ := μ.map (fun ω ↦ (prefixTuple ω, Y sLast ω)))
      (ν := (μ.map prefixTuple) ⊗ₘ stepKernel)
      (s := B ×ˢ A) (t := B ×ˢ A)
      (measure_lt_top _ _).ne (measure_lt_top _ _).ne).mp hreal

section PairLaw

variable {κ : NNReal → Kernel E E}
  {P : E → ProbabilityMeasure Ω} {Y : NNReal → Ω → E}

/-- Conditioning the future state event `{Y (s + t) ∈ A}` on the
present state `Y s` gives the kernel row `κ t (Y s ·)`. -/
private lemma markovRealization_futureEvent_condExp_eq_kernelRow
    (hY : HasMarkovKernelTransitions κ P Y) (x : E) (s t : NNReal)
    {A : Set E} (hA : MeasurableSet A) :
    (P x : Measure Ω)⟦Y (s + t) ⁻¹' A | MeasurableSpace.comap (Y s) inferInstance⟧ =ᵐ[
        (P x : Measure Ω)]
      fun ω ↦ ((κ t) (Y s ω)).real A := by
  let μ : Measure Ω := (P x : Measure Ω)
  have hHist :
      μ⟦Y (s + t) ⁻¹' A | generatedFiltrationSpace Y s⟧ =ᵐ[μ]
        fun ω ↦ ((κ t) (Y s ω)).real A := by
    -- Proof comment: this is exactly the event-level Markov field carried by the realization.
    simpa [μ, add_comm t s] using hY.markov_property x hA s t
  have hNat :
      μ⟦Y (s + t) ⁻¹' A | generatedFiltrationSpace Y s⟧ =ᵐ[μ]
        μ⟦Y (s + t) ⁻¹' A | MeasurableSpace.comap (Y s) inferInstance⟧ := by
    -- Proof comment: the derived natural Markov property identifies conditioning on the whole
    -- history with conditioning only on the present state.
    simpa [μ] using
      (ProbabilityTheory.HasMarkovKernelTransitions.hasNaturalMarkovProperty
        hY x).2
        (s := s) (u := s + t) (le_add_of_nonneg_right t.2) (A := A) hA
  exact hNat.symm.trans hHist

/-- The rectangle mass of the joint law of the present state `Y s` and
the future state `Y (s + t)` is the present-state integral of the kernel row `κ t`. -/
private lemma markovRealization_pairLaw_realProd_eq_stateIntegral
    (hY : HasMarkovKernelTransitions κ P Y) (x : E) (s t : NNReal)
    {hs ht : Set E} (hs_meas : MeasurableSet hs) (ht_meas : MeasurableSet ht) :
    let μ : Measure Ω := (P x : Measure Ω)
    let H : Ω → E := Y s
    let next : Ω → E := Y (s + t)
    (μ.map (fun ω ↦ (H ω, next ω))).real (hs ×ˢ ht) =
      ∫ ω in H ⁻¹' hs, ((κ t) (H ω)).real ht ∂μ := by
  set μ : Measure Ω := (P x : Measure Ω)
  set H : Ω → E := Y s
  set next : Ω → E := Y (s + t)
  have hH_meas : Measurable H := by
    -- Proof comment: the present-state map is measurable by the realization interface.
    simpa [H] using hY.measurable_process s
  have hnext_meas : Measurable next := by
    -- Proof comment: the future-state map is another measurable time slice of the realization.
    simpa [next] using hY.measurable_process (s + t)
  have hpair_meas : Measurable (fun ω ↦ (H ω, next ω)) := by
    exact hH_meas.prod hnext_meas
  have hnext_pre_meas : MeasurableSet (next ⁻¹' ht) := hnext_meas ht_meas
  have hIndicatorInt :
      Integrable (Set.indicator (next ⁻¹' ht) (fun _ ↦ (1 : ℝ))) μ := by
    -- Proof comment: indicators of measurable events are integrable under the probability law.
    exact (integrable_const (1 : ℝ)).indicator hnext_pre_meas
  have hcond :
      μ⟦next ⁻¹' ht | MeasurableSpace.comap H inferInstance⟧ =ᵐ[μ]
        fun ω ↦ ((κ t) (H ω)).real ht := by
    -- Proof comment: specialize the event-level kernel-row identity to the future event `ht`.
    simpa [μ, H, next] using
      markovRealization_futureEvent_condExp_eq_kernelRow hY x s t ht_meas
  calc
    (μ.map (fun ω ↦ (H ω, next ω))).real (hs ×ˢ ht)
        = ENNReal.toReal ((μ.map (fun ω ↦ (H ω, next ω))) (hs ×ˢ ht)) := by
            rfl
    _ = ENNReal.toReal (μ ((fun ω ↦ (H ω, next ω)) ⁻¹' (hs ×ˢ ht))) := by
          rw [Measure.map_apply hpair_meas (hs_meas.prod ht_meas)]
    _ = ENNReal.toReal (μ (H ⁻¹' hs ∩ next ⁻¹' ht)) := by
          have hpre :
              (fun ω ↦ (H ω, next ω)) ⁻¹' (hs ×ˢ ht) = H ⁻¹' hs ∩ next ⁻¹' ht := by
            ext ω
            simp [Set.preimage, H, next]
          rw [hpre]
    _ = ∫ ω in H ⁻¹' hs ∩ next ⁻¹' ht, (1 : ℝ) ∂μ := by
          symm
          exact MeasureTheory.setIntegral_one_eq_measureReal
    _ = ∫ ω in H ⁻¹' hs, Set.indicator (next ⁻¹' ht) (fun _ ↦ (1 : ℝ)) ω ∂μ := by
          -- Proof comment: first restrict to the present-state event and then expose the future
          -- event by an indicator on the restricted measure.
          calc
            ∫ ω in H ⁻¹' hs ∩ next ⁻¹' ht, (1 : ℝ) ∂μ
                = (μ.restrict (H ⁻¹' hs)).real (next ⁻¹' ht) := by
                    rw [MeasureTheory.measureReal_restrict_apply (μ := μ) (s := H ⁻¹' hs)
                      (t := next ⁻¹' ht) hnext_pre_meas, Set.inter_comm,
                      ← MeasureTheory.setIntegral_one_eq_measureReal]
            _ = ∫ ω, Set.indicator (next ⁻¹' ht) (fun _ ↦ (1 : ℝ)) ω ∂μ.restrict (H ⁻¹' hs) := by
                  rw [MeasureTheory.integral_indicator hnext_pre_meas]
                  exact MeasureTheory.setIntegral_one_eq_measureReal.symm
            _ = ∫ ω in H ⁻¹' hs, Set.indicator (next ⁻¹' ht) (fun _ ↦ (1 : ℝ)) ω ∂μ := by
                  rfl
    _ = ∫ ω in H ⁻¹' hs,
          (μ⟦next ⁻¹' ht | MeasurableSpace.comap H inferInstance⟧) ω ∂μ := by
          -- Proof comment: conditional expectation preserves the integral over any
          -- `σ(Y s)`-measurable event.
          symm
          exact
            MeasureTheory.setIntegral_condExp hH_meas.comap_le hIndicatorInt
              ⟨hs, hs_meas, rfl⟩
    _ = ∫ ω in H ⁻¹' hs, ((κ t) (H ω)).real ht ∂μ := by
          -- Proof comment: replace the conditional probability by the kernel row on the
          -- present-state sigma-algebra.
          refine MeasureTheory.setIntegral_congr_ae (hH_meas hs_meas) ?_
          filter_upwards [hcond] with ω hω hωhs
          exact hω

/-- The rectangle mass of the composition product
`(P x).map (Y s) ⊗ₘ κ t` matches the same present-state integral as the joint law. -/
private lemma markovRealization_compProd_realProd_eq_stateIntegral
    {κ : NNReal → Kernel E E} {P : E → ProbabilityMeasure Ω} {Y : NNReal → Ω → E}
    (hY : HasMarkovKernelTransitions κ P Y) (x : E) (s t : NNReal) [IsMarkovKernel (κ t)]
    {hs ht : Set E} (hs_meas : MeasurableSet hs) (ht_meas : MeasurableSet ht) :
    let μ : Measure Ω := (P x : Measure Ω)
    let H : Ω → E := Y s
    (μ.map H ⊗ₘ κ t).real (hs ×ˢ ht) =
      ∫ ω in H ⁻¹' hs, ((κ t) (H ω)).real ht ∂μ := by
  set μ : Measure Ω := (P x : Measure Ω)
  set H : Ω → E := Y s
  have hH_meas : Measurable H := by
    -- Proof comment: the present-state map is measurable by the realization interface.
    simpa [H] using hY.measurable_process s
  have hrow_meas : Measurable fun y ↦ ((κ t) y).real ht := by
    -- Proof comment: kernel-row masses on a measurable target set vary measurably with the
    -- present state.
    exact ((κ t).measurable_coe ht_meas).ennreal_toReal
  calc
    (μ.map H ⊗ₘ κ t).real (hs ×ˢ ht)
        = ∫ z in hs ×ˢ ht, (1 : ℝ) ∂(μ.map H ⊗ₘ κ t) := by
            symm
            exact MeasureTheory.setIntegral_one_eq_measureReal
    _ = ∫ y in hs, ∫ z in ht, (1 : ℝ) ∂(κ t y) ∂(μ.map H) := by
          have hone :
              Integrable (fun _ : E × E ↦ (1 : ℝ)) (μ.map H ⊗ₘ κ t) := by
            simp
          exact MeasureTheory.Measure.setIntegral_compProd hs_meas ht_meas hone.integrableOn
    _ = ∫ y in hs, ((κ t) y).real ht ∂(μ.map H) := by
          refine integral_congr_ae <| Filter.Eventually.of_forall fun y ↦ ?_
          simp
    _ = ∫ ω in H ⁻¹' hs, ((κ t) (H ω)).real ht ∂μ := by
          exact
            MeasureTheory.setIntegral_map hs_meas hrow_meas.aestronglyMeasurable
              hH_meas.aemeasurable

/-- The joint law of `(Y s, Y (s + t))` factors as the law of `Y s`
followed by the kernel row `κ t`. -/
theorem HasMarkovKernelTransitions.map_pair_eq_compProd
    (hY : HasMarkovKernelTransitions κ P Y) (x : E) (s t : NNReal) :
    (P x : Measure Ω).map (fun ω ↦ (Y s ω, Y (s + t) ω)) =
      ((P x : Measure Ω).map (Y s)) ⊗ₘ κ t := by
  -- Local instance justification (proof-local temporary data): the rectangle and finiteness lemmas infer the kernel classes for the lag selected by the transition law.
  letI : IsMarkovKernel (κ t) := hY.isMarkovKernel t
  -- Proof comment: compare the two candidate measures on measurable rectangles and then invoke
  -- product-measure extensionality.
  refine Measure.ext_prod ?_
  intro hs ht hs_meas ht_meas
  have hreal :
      ((P x : Measure Ω).map (fun ω ↦ (Y s ω, Y (s + t) ω))).real (hs ×ˢ ht) =
        ((((P x : Measure Ω).map (Y s)) ⊗ₘ κ t).real (hs ×ˢ ht)) := by
    calc
      ((P x : Measure Ω).map (fun ω ↦ (Y s ω, Y (s + t) ω))).real (hs ×ˢ ht)
          = ∫ ω in (Y s) ⁻¹' hs, ((κ t) (Y s ω)).real ht ∂(P x : Measure Ω) := by
              simpa using
                (markovRealization_pairLaw_realProd_eq_stateIntegral hY x s t hs_meas ht_meas)
      _ = ((((P x : Measure Ω).map (Y s)) ⊗ₘ κ t).real (hs ×ˢ ht)) := by
            symm
            simpa using
              (markovRealization_compProd_realProd_eq_stateIntegral hY x s t hs_meas ht_meas)
  exact
    (MeasureTheory.measureReal_eq_measureReal_iff
      (μ := (P x : Measure Ω).map (fun ω ↦ (Y s ω, Y (s + t) ω)))
      (ν := ((P x : Measure Ω).map (Y s)) ⊗ₘ κ t)
      (s := hs ×ˢ ht) (t := hs ×ˢ ht)
      (measure_lt_top _ _).ne (measure_lt_top _ _).ne).mp hreal

end PairLaw

/-- Evaluating a Markov-kernel composition against a restricted
pushforward is the same as integrating the kernel row over the restricted source event. -/
private lemma kernelComp_restrictMap_real_eq_setIntegral
    {α : Type*} [MeasurableSpace α]
    (κ : Kernel α E) [IsMarkovKernel κ]
    (μ : Measure Ω) [IsFiniteMeasure μ] {Y : Ω → α} (hY : Measurable Y)
    {B : Set Ω} (_hB : MeasurableSet B) {A : Set E} (hA : MeasurableSet A) :
    ((κ ∘ₘ ((μ.restrict B).map Y)).real A) = ∫ ω in B, (κ (Y ω)).real A ∂μ := by
  let ν : Measure α := (μ.restrict B).map Y
  have hkernel_int :
      Integrable (fun y : α ↦ (κ y).real A) ν := by
    -- Proof comment: every kernel row is a probability measure, so its mass on `A` is integrable.
    simpa [ν] using
      (ProbabilityTheory.Kernel.IsMarkovKernel.integrable (μ := ν) (κ := κ) hA)
  have hkernel_nonneg :
      0 ≤ᵐ[ν] fun y : α ↦ (κ y).real A :=
    Filter.Eventually.of_forall fun _ ↦ MeasureTheory.measureReal_nonneg
  have hcomp_real :
      ((κ ∘ₘ ν).real A) = ∫ y, (κ y).real A ∂ν := by
    rw [MeasureTheory.measureReal_def, MeasureTheory.Measure.bind_apply hA
      (ProbabilityTheory.Kernel.aemeasurable _)]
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
            exact MeasureTheory.ofReal_integral_eq_lintegral_ofReal hkernel_int hkernel_nonneg
    rw [hlintegral, ENNReal.toReal_ofReal]
    exact integral_nonneg_of_ae hkernel_nonneg
  have hmap_real :
      ∫ y, (κ y).real A ∂ν = ∫ ω in B, (κ (Y ω)).real A ∂μ := by
    -- Proof comment: pull the kernel-row integral back through the restricted present-state map.
    change ∫ y, (κ y).real A ∂((μ.restrict B).map Y) = ∫ ω, (κ (Y ω)).real A ∂(μ.restrict B)
    rw [MeasureTheory.integral_map hY.aemeasurable hkernel_int.aestronglyMeasurable]
  calc
    ((κ ∘ₘ ((μ.restrict B).map Y)).real A) = ∫ y, (κ y).real A ∂ν := by
      simpa [ν] using hcomp_real
    _ = ∫ ω in B, (κ (Y ω)).real A ∂μ := by
      simpa [ν] using hmap_real

/-- On every history event at time `s`, the restricted future law is the
composition of the restricted present-state law with the kernel row `κ t`. -/
theorem HasMarkovKernelTransitions.restrictMap_eq_kernelComp
    {T : Type*} [Preorder T] [Add T]
    {κ : T → Kernel E E} {P : E → ProbabilityMeasure Ω} {Y : T → Ω → E}
    (hY : HasMarkovKernelTransitions κ P Y) (x : E) (s t : T)
    {B : Set Ω} (hB : MeasurableSet[generatedFiltrationSpace Y s] B) :
    (((P x : Measure Ω).restrict B).map (Y (t + s))) =
      (κ t) ∘ₘ (((P x : Measure Ω).restrict B).map (Y s)) := by
  let μ : Measure Ω := (P x : Measure Ω)
  -- Local instance justification (proof-local temporary data): the composition and its finiteness require an inferred kernel class for the lag selected by the transition law.
  letI : IsMarkovKernel (κ t) := hY.isMarkovKernel t
  have hgenerated_le : generatedFiltrationSpace Y s ≤ ‹MeasurableSpace Ω› := by
    rw [← generatedFiltration_apply Y hY.measurable_process s]
    exact (generatedFiltration Y hY.measurable_process).le s
  have hB_ambient : MeasurableSet B := hgenerated_le B hB
  refine Measure.ext fun A hA ↦ ?_
  let futureEvent : Set Ω := Y (t + s) ⁻¹' A
  have hfuture_meas : MeasurableSet futureEvent := by
    simpa [futureEvent] using (hY.measurable_process (t + s)) hA
  have hleft_real :
      (((μ.restrict B).map (Y (t + s))).real A) =
        ∫ ω in B, ((κ t) (Y s ω)).real A ∂μ := by
    have hIndicatorInt :
        Integrable (Set.indicator futureEvent (fun _ ↦ (1 : ℝ))) μ :=
      (integrable_const (1 : ℝ)).indicator hfuture_meas
    have hmarkov :
        μ⟦futureEvent | generatedFiltrationSpace Y s⟧ =ᵐ[μ]
          fun ω ↦ ((κ t) (Y s ω)).real A := by
      -- Proof comment: this is the event-level Markov field at the time pair `(s, t)`.
      simpa [μ, futureEvent] using hY.markov_property x hA s t
    have hmass :
        μ.real (B ∩ futureEvent) = ∫ ω in B, ((κ t) (Y s ω)).real A ∂μ := by
      calc
        μ.real (B ∩ futureEvent)
            = ∫ ω in B, (μ⟦futureEvent | generatedFiltrationSpace Y s⟧) ω ∂μ := by
                rw [MeasureTheory.setIntegral_condExp hgenerated_le hIndicatorInt hB,
                  ← MeasureTheory.integral_indicator hB_ambient]
                simpa [futureEvent, Set.indicator_indicator, Set.inter_assoc,
                  Set.inter_left_comm, Set.inter_comm, smul_eq_mul] using
                  (MeasureTheory.integral_indicator_const (μ := μ) (1 : ℝ)
                    (hB_ambient.inter hfuture_meas)).symm
        _ = ∫ ω in B, ((κ t) (Y s ω)).real A ∂μ := by
              exact MeasureTheory.integral_congr_ae hmarkov.restrict
    calc
      (((μ.restrict B).map (Y (t + s))).real A) = (μ.restrict B).real futureEvent := by
        simpa [futureEvent] using
          MeasureTheory.map_measureReal_apply
            (μ := μ.restrict B) (f := Y (t + s)) (hY.measurable_process (t + s)) hA
      _ = μ.real (futureEvent ∩ B) := by
        simpa [futureEvent] using
          (MeasureTheory.measureReal_restrict_apply (μ := μ) (s := B) (t := futureEvent)
            hfuture_meas)
      _ = ∫ ω in B, ((κ t) (Y s ω)).real A ∂μ := by
        simpa [futureEvent, Set.inter_comm] using hmass
  have hright_real :
      (((κ t) ∘ₘ (((μ.restrict B).map (Y s)))).real A) =
        ∫ ω in B, ((κ t) (Y s ω)).real A ∂μ := by
    exact kernelComp_restrictMap_real_eq_setIntegral
      (κ t) μ (hY.measurable_process s) hB_ambient hA
  exact
    (MeasureTheory.measureReal_eq_measureReal_iff
      (μ := ((μ.restrict B).map (Y (t + s))))
      (ν := (κ t) ∘ₘ (((μ.restrict B).map (Y s))))
      (s := A) (t := A)).mp
      (hleft_real.trans hright_real.symm)

end ProbabilityTheory

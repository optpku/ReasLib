/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Process.Markov.Strong
public import ReasLib.Probability.Process.Markov.FutureLaw
public import ReasLib.Probability.Process.Stopping.Slices
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Probability.Notation
import ReasLib.Probability.Kernel.MeasureComp
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Conditional laws after a stopping time

On countable time sets, the deterministic future-path formula extends
to stopping times by applying it on each time slice. In particular,
a homogeneous Markov process indexed by a countable additive submonoid
of nonnegative reals closed under ordered differences has the strong
Markov property. In discrete time the property is equivalent to a test
on measurable events of the whole shifted path. Their conditional
probabilities are the path-kernel masses at the stopped state.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 17.
-/

public section

open MeasureTheory
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory

namespace ProbabilityTheory

section CountableTime

variable {I Ω E : Type*} [LinearOrder I] [AddCommMonoid I] [Countable I]
variable [MeasurableSpace Ω] [MeasurableSpace E]
variable {X : I → Ω → E} {P : E → ProbabilityMeasure Ω} {κ : Kernel E (I → E)}

/-- A measurable functional of the future path after a stopping time is measurable
when the process has measurable coordinates and the time set is countable. -/
private theorem measurable_stoppedFutureFunctional
    (hX : ∀ t, Measurable (X t)) {τ : Ω → WithTop I}
    (hτ : IsStoppingTime (processFiltration X) τ) {f : (I → E) → ℝ}
    (hf : Measurable f) :
    Measurable (fun ω ↦ f (futurePathAfterStoppingTime X τ ω)) :=
  hf.comp (measurable_futurePathAfterStoppingTime hX hτ)

/-- A bounded measurable functional of the stopped future path is integrable under
each starting probability law. -/
private theorem integrable_stoppedFutureFunctional
    (hX : ∀ t, Measurable (X t)) (x : E) {τ : Ω → WithTop I}
    (hτ : IsStoppingTime (processFiltration X) τ) {f : (I → E) → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ y, |f y| ≤ C) :
    Integrable (fun ω ↦ f (futurePathAfterStoppingTime X τ ω)) (P x : Measure Ω) :=
  Integrable.of_bound (measurable_stoppedFutureFunctional hX hτ hf).aestronglyMeasurable
    C (ae_of_all _ fun ω ↦ by
      simpa only [Real.norm_eq_abs] using hC (futurePathAfterStoppingTime X τ ω))

/-- The deterministic future-path formula of a coordinatewise measurable process also
gives the stopped-path conditional expectation on the fiber of each nonnegative time.
The identity is almost everywhere for the starting law restricted to that fiber. -/
theorem HasFuturePathFormula.stoppedCondExp_eq_on_timeSlice
    (hFuture : HasFuturePathFormula X P κ) (hX : ∀ t, Measurable (X t))
    (x : E) {τ : Ω → WithTop I} (hτ : IsStoppingTime (processFiltration X) τ)
    {f : (I → E) → ℝ} (hf : Measurable f) (hbound : ∃ C : ℝ, ∀ y, |f y| ≤ C)
    (s : I) (hs : 0 ≤ s) :
    ((P x : Measure Ω)[fun ω ↦ f (futurePathAfterStoppingTime X τ ω) | hτ.measurableSpace]) =ᵐ[
      (P x : Measure Ω).restrict {ω | τ ω = s}]
      fun ω ↦ ∫ y, f y ∂κ (stoppedValue X τ ω) := by
  let μ : Measure Ω := (P x : Measure Ω)
  let slice : Set Ω := {ω | τ ω = s}
  let gStopped : Ω → ℝ := fun ω ↦ f (futurePathAfterStoppingTime X τ ω)
  let gFixed : Ω → ℝ := fun ω ↦ f (futurePath X s ω)
  have hRestrict :
      μ[gStopped | hτ.measurableSpace] =ᵐ[μ.restrict slice] μ[gStopped | processFiltration X s] :=
    condExp_stopping_time_ae_eq_restrict_eq_of_countable (μ := μ) (f := gStopped) hτ s
  have hslice : MeasurableSet[processFiltration X s] slice :=
    hτ.measurableSet_eq_of_countable s
  have hsliceAmbient : MeasurableSet slice := (processFiltration X).le s _ hslice
  obtain ⟨C, hC⟩ := hbound
  have hBdd : Bornology.IsBounded (Set.range f) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩
    rintro _ ⟨y, rfl⟩
    simpa only [Real.norm_eq_abs] using hC y
  have hStopped : Integrable gStopped μ :=
    integrable_stoppedFutureFunctional (P := P) hX x hτ hf hC
  have hFixed : Integrable gFixed μ :=
    Integrable.of_bound (hf.comp (measurable_futurePath X hX s)).aestronglyMeasurable
      C (Filter.Eventually.of_forall fun ω ↦ by
        simpa only [Real.norm_eq_abs] using hC (futurePath X s ω))
  have hInput : slice.indicator gStopped =ᵐ[μ] slice.indicator gFixed := by
    refine Filter.EventuallyEq.of_eq ?_
    funext ω
    by_cases hω : ω ∈ slice
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]
      exact congrArg f (futurePathAfterStoppingTime_eq_futurePath X τ hω)
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω]
  -- The fiber belongs to the time-`s` history, so its indicator can move outside
  -- each fixed-time conditional expectation.
  have hCompare :
      μ[gStopped | processFiltration X s] =ᵐ[μ.restrict slice]
        μ[gFixed | processFiltration X s] := by
    rw [ae_eq_restrict_iff_indicator_ae_eq hsliceAmbient]
    exact (condExp_indicator hStopped hslice).symm.trans <|
      (condExp_congr_ae (μ := μ) (m := processFiltration X s) hInput).trans
        (condExp_indicator hFixed hslice)
  have hDeterministic :
      μ[gFixed | processFiltration X s] =ᵐ[μ] fun ω ↦ ∫ y, f y ∂κ (X s ω) := by
    rw [processFiltration_eq_generatedFiltrationSpace X hX s]
    exact hFuture hf hBdd s x hs
  have hState :
      (fun ω ↦ ∫ y, f y ∂κ (X s ω)) =ᵐ[μ.restrict slice]
        fun ω ↦ ∫ y, f y ∂κ (stoppedValue X τ ω) := by
    rw [Filter.EventuallyEq, ae_restrict_iff' hsliceAmbient]
    exact Filter.Eventually.of_forall fun ω hω ↦ by
      rw [stoppedValue_eq_on_timeSlice X τ (s := s) hω]
  have hDeterministicOnSlice :
      μ[gFixed | processFiltration X s] =ᵐ[μ.restrict slice] fun ω ↦ ∫ y, f y ∂κ (X s ω) :=
    ae_restrict_of_ae hDeterministic
  exact hRestrict.trans (hCompare.trans (hDeterministicOnSlice.trans hState))

/-- On a countable linearly ordered additive time set of nonnegative times, the deterministic
future-path formula for a coordinatewise measurable process implies the strong Markov
property for the same starting laws and path kernel. -/
theorem HasFuturePathFormula.hasStrongMarkovProperty
    (hFuture : HasFuturePathFormula X P κ) (hX : ∀ t, Measurable (X t))
    (hnonneg : ∀ s : I, 0 ≤ s) :
    HasStrongMarkovProperty P X κ := by
  intro x τ hτ hfinite f hf hbound
  let μ : Measure Ω := (P x : Measure Ω)
  let lhs : Ω → ℝ :=
    μ[fun ω ↦ f (futurePathAfterStoppingTime X τ ω) | hτ.measurableSpace]
  let rhs : Ω → ℝ := fun ω ↦ ∫ y, f y ∂κ (stoppedValue X τ ω)
  have hFiniteUnion : {ω | τ ω ≠ ⊤} = ⋃ s : I, {ω | τ ω = s} := by
    ext ω
    constructor
    · intro hω
      obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hω
      exact Set.mem_iUnion.2 ⟨s, hs.symm⟩
    · intro hω
      obtain ⟨s, hs⟩ := Set.mem_iUnion.mp hω
      exact hs.trans_ne WithTop.coe_ne_top
  have hOnFinite : lhs =ᵐ[μ.restrict {ω | τ ω ≠ ⊤}] rhs := by
    rw [hFiniteUnion, ae_eq_restrict_iUnion_iff]
    intro s
    exact hFuture.stoppedCondExp_eq_on_timeSlice hX x hτ hf hbound s (hnonneg s)
  have hFiniteMeas : MeasurableSet {ω | τ ω ≠ ⊤} := by
    rw [hFiniteUnion]
    exact MeasurableSet.iUnion fun s ↦
      (processFiltration X).le s _ (hτ.measurableSet_eq_of_countable s)
  have hOnFiniteGlobal := (ae_restrict_iff' hFiniteMeas).mp hOnFinite
  change lhs =ᵐ[μ] rhs
  filter_upwards [hfinite, hOnFiniteGlobal] with ω hω hEq
  exact hEq hω

end CountableTime

section DiscreteTime

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

/-- The strong Markov property for a coordinatewise measurable discrete-time process is
equivalent to the following event test. Under each starting law, for every natural-valued
stopping time and measurable event of the whole shifted path, the conditional probability
given the stopping-time σ-algebra is the mass assigned by the path kernel at the stopped
state. The strong Markov property itself allows extended stopping times that are finite
almost surely under the starting law. -/
theorem hasStrongMarkovProperty_iff_futurePathLaw
    [StandardBorelSpace E] [Nonempty E] (X : ℕ → Ω → E) (hX : ∀ n, Measurable (X n))
    (P : E → ProbabilityMeasure Ω) (κ : Kernel E (ℕ → E)) [IsMarkovKernel κ] :
    HasStrongMarkovProperty P X κ ↔
      ∀ x (τ : Ω → ℕ),
        ∀ (hτ : IsStoppingTime (generatedFiltration X hX) fun ω ↦ (τ ω : WithTop ℕ)),
          ∀ ⦃A : Set (ℕ → E)⦄, MeasurableSet A →
            (P x)⟦futurePathAfterStoppingTime X (fun ω ↦ (τ ω : WithTop ℕ)) ⁻¹' A
              | hτ.measurableSpace⟧ =ᵐ[(P x : Measure Ω)] fun ω ↦ (κ (X (τ ω) ω)).real A := by
  constructor
  · intro hStrong x τ hτ A hA
    let τ' : Ω → WithTop ℕ := fun ω ↦ τ ω
    let Y := futurePathAfterStoppingTime X τ'
    have hFiltration := processFiltration_eq_generatedFiltration X hX
    have hτ_process : IsStoppingTime (processFiltration X) τ' :=
      hFiltration.symm ▸ hτ
    have transport {F G : Filtration ℕ ‹MeasurableSpace Ω›} (e : F = G)
        (hF : IsStoppingTime F τ') (hG : IsStoppingTime G τ') :
        hF.measurableSpace = hG.measurableSpace := by
      subst G
      rfl
    have hspace := transport hFiltration hτ_process hτ
    have hfinite : ∀ᵐ ω ∂(P x : Measure Ω), τ' ω ≠ ⊤ :=
      ae_of_all _ fun ω ↦ WithTop.coe_ne_top
    let f : (ℕ → E) → ℝ := A.indicator fun _ ↦ 1
    have hf : Measurable f := measurable_const.indicator hA
    have hbound : ∃ C : ℝ, ∀ y, |f y| ≤ C := by
      refine ⟨1, fun y ↦ ?_⟩
      by_cases hy : y ∈ A <;> simp [f, hy]
    have hcond := (hasStrongMarkovProperty_iff P X κ).mp hStrong x τ' hτ_process hfinite f hf hbound
    have htest : (fun ω ↦ f (Y ω)) = (Y ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) := by
      funext ω
      by_cases hω : Y ω ∈ A <;> simp [f, hω]
    change (P x)⟦Y ⁻¹' A | hτ.measurableSpace⟧ =ᵐ[(P x : Measure Ω)]
      fun ω ↦ (κ (X (τ ω) ω)).real A
    change (P x : Measure Ω)[(fun ω ↦ f (Y ω)) | hτ_process.measurableSpace] =ᵐ[
      (P x : Measure Ω)] fun ω ↦ ∫ y, f y ∂κ (stoppedValue X τ' ω) at hcond
    rw [htest, hspace] at hcond
    filter_upwards [hcond] with ω hω
    have hState : stoppedValue X τ' ω = X (τ ω) ω :=
      congrFun (stoppedValue_coe_eq_eval X τ) ω
    rw [hω, hState]
    exact integral_indicator_one hA
  · intro hLaw
    have hFuture : HasFuturePathFormula X P κ := by
      intro f hf hbounded s x _
      let μ : Measure Ω := (P x : Measure Ω)
      let F := generatedFiltration X hX
      let τs : Ω → ℕ := fun _ ↦ s
      have hτs : IsStoppingTime F (fun ω ↦ (τs ω : WithTop ℕ)) :=
        isStoppingTime_const F s
      have hspace : hτs.measurableSpace = F s :=
        IsStoppingTime.measurableSpace_const F s
      have hshift : futurePathAfterStoppingTime X (fun ω ↦ (τs ω : WithTop ℕ)) =
          futurePath X s := by
        funext ω
        exact futurePathAfterStoppingTime_eq_futurePath X _ (s := s) (ω := ω) rfl
      have hEvent {A : Set (ℕ → E)} (hA : MeasurableSet A) :
          μ⟦futurePath X s ⁻¹' A | F s⟧ =ᵐ[μ] fun ω ↦ (κ (X s ω)).real A := by
        simpa only [hshift, hspace] using hLaw x τs hτs hA
      have hpath := measurable_futurePath X hX s
      have hHistory : F s ≤ ‹MeasurableSpace Ω› := F.le s
      obtain ⟨C, hC⟩ := hbounded.exists_norm_le
      have hfC (y : ℕ → E) : ‖f y‖ ≤ C := hC _ ⟨y, rfl⟩
      have hInt : Integrable (fun ω ↦ f (futurePath X s ω)) μ :=
        Integrable.of_bound (hf.comp hpath).aestronglyMeasurable C (ae_of_all _ fun ω ↦ hfC _)
      have hKernel : Measurable fun z : E ↦ ∫ y, f y ∂κ z :=
        hf.stronglyMeasurable.integral_kernel.measurable
      have hKernelHistory :
          Measurable[F s] fun ω ↦ ∫ y, f y ∂κ (X s ω) :=
        hKernel.comp (adapted_generatedFiltration hX s)
      have hRestrictedLaw {B : Set Ω} (hB : MeasurableSet[F s] B) :
          (μ.restrict B).map (futurePath X s) = κ ∘ₘ ((μ.restrict B).map (X s)) := by
        refine Measure.ext fun A hA ↦ ?_
        let D := futurePath X s ⁻¹' A
        have hD : MeasurableSet D := hpath hA
        have hIndicator : Integrable (D.indicator (fun _ ↦ (1 : ℝ))) μ :=
          (integrable_const (1 : ℝ)).indicator hD
        apply (measureReal_eq_measureReal_iff
          (measure_ne_top ((μ.restrict B).map (futurePath X s)) A)
          (measure_ne_top (κ ∘ₘ ((μ.restrict B).map (X s))) A)).mp
        calc
          ((μ.restrict B).map (futurePath X s)).real A = (μ.restrict B).real D :=
            map_measureReal_apply hpath hA
          _ = ∫ ω in B, D.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ :=
            (integral_indicator_one (μ := μ.restrict B) hD).symm
          _ = ∫ ω in B, (μ⟦D | F s⟧) ω ∂μ :=
            (setIntegral_condExp hHistory hIndicator hB).symm
          _ = ∫ ω in B, (κ (X s ω)).real A ∂μ :=
            integral_congr_ae (hEvent hA).restrict
          _ = (κ ∘ₘ ((μ.restrict B).map (X s))).real A :=
            (Measure.comp_restrictMap_real_eq_setIntegral κ μ (hX s)
              (hHistory B hB) hA).symm
      refine (ae_eq_condExp_of_forall_setIntegral_eq hHistory hInt ?_ ?_
        hKernelHistory.aestronglyMeasurable).symm
      · intro B _ hμB
        refine IntegrableOn.of_bound hμB (hKernel.comp (hX s)).aestronglyMeasurable C ?_
        refine ae_of_all _ fun ω ↦ ?_
        simpa [measureReal_def] using
          (norm_integral_le_of_norm_le_const (μ := κ (X s ω)) (ae_of_all _ hfC))
      · intro B hB _
        let ν := (μ.restrict B).map (X s)
        have hMix : κ ∘ₘ ν = (κ ∘ₖ Kernel.const Unit ν) () :=
          Measure.comp_eq_comp_const_apply
        have hLawB : (μ.restrict B).map (futurePath X s) = (κ ∘ₖ Kernel.const Unit ν) () :=
          (hRestrictedLaw hB).trans hMix
        have hTestInt : Integrable f ((μ.restrict B).map (futurePath X s)) :=
          Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hfC)
        have hMixInt : Integrable f ((κ ∘ₖ Kernel.const Unit ν) ()) := hLawB ▸ hTestInt
        symm
        calc
          ∫ ω in B, f (futurePath X s ω) ∂μ =
              ∫ y, f y ∂((μ.restrict B).map (futurePath X s)) :=
            (integral_map hpath.aemeasurable hf.aestronglyMeasurable).symm
          _ = ∫ y, f y ∂((κ ∘ₖ Kernel.const Unit ν) ()) := by rw [hLawB]
          _ = ∫ z, ∫ y, f y ∂κ z ∂ν := Kernel.integral_comp hMixInt
          _ = ∫ ω in B, ∫ y, f y ∂κ (X s ω) ∂μ :=
            integral_map (hX s).aemeasurable hKernel.aestronglyMeasurable
    exact hFuture.hasStrongMarkovProperty hX Nat.zero_le

end DiscreteTime

/-- A time-homogeneous Markov process on a countable additive submonoid of the nonnegative
reals closed under ordered differences satisfies the strong Markov property for its natural
filtration and the same path kernel. -/
theorem IsTimeHomogeneousMarkovProcess.hasStrongMarkovProperty
    {I : AddSubmonoid NNReal} [Countable I]
    {Ω : Type*} [MeasurableSpace Ω] {E : Type*} [MeasurableSpace E]
    (X : I → Ω → E) (P : E → ProbabilityMeasure Ω) (κ : Kernel E (I → E))
    (hsub : ∀ ⦃s t : I⦄, s ≤ t → t.1 - s.1 ∈ I)
    [hMarkov : IsTimeHomogeneousMarkovProcess X P κ] :
    HasStrongMarkovProperty P X κ :=
  (IsTimeHomogeneousMarkovProcess.futurePathFormula X P κ hsub).hasStrongMarkovProperty
    hMarkov.measurable_process (fun s ↦ show (0 : NNReal) ≤ (s : NNReal) from zero_le)

end ProbabilityTheory

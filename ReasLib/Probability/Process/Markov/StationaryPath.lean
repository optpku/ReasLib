/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Xuanzhi Ren
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@cdaedff51aa8473d10341ae5afb27386db4d11c1:ReasBook/Books/ProbabilityTheory_Klenke_2020/README.md (formalization contributor).
-/

module

public import ReasLib.Probability.Process.Markov.FutureLaw
public import ReasLib.Probability.Process.Markov.Matrix
public import ReasLib.Probability.Kernel.InvariantDistributions
public import ReasLib.MeasureTheory.MeasurableSpace.Pi
import ReasLib.Data.Stream.Iterate
import ReasLib.Probability.Kernel.MeasureComp
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-!
# Stationary path laws of matrix Markov chains

Mixing the starting laws with weights from an initial probability
distribution gives a probability law for the realization. Its pushforward
to the trajectory space is the corresponding mixture of path-kernel rows.
For an invariant initial distribution, every coordinate has that
distribution and the one-sided shift preserves the path law. The module
also gives formulas for two-time singleton probabilities and for
integrating future event probabilities against a history event.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 20.
-/

public section

open MeasureTheory Filter
open scoped ENNReal ProbabilityTheory Topology

noncomputable section

universe u v

namespace ProbabilityTheory

variable {E : Type u} [MeasurableSpace E] [DiscreteMeasurableSpace E] [Countable E]
variable {Ω : Type v} [MeasurableSpace Ω]

/-- The stationary law `P_π` obtained by mixing the laws `P x` against the initial distribution
`π`. -/
@[expose] def stationaryLaw (P : E → ProbabilityMeasure Ω) (π : ProbabilityMeasure E) : Measure Ω :=
  (Kernel.ofFunOfCountable fun x ↦ (P x : Measure Ω)) ∘ₘ (π : Measure E)

/-- A countable kernel with probability rows is a Markov kernel. -/
instance isMarkovKernel_probabilityFamily (P : E → ProbabilityMeasure Ω) :
    IsMarkovKernel (Kernel.ofFunOfCountable fun x ↦ (P x : Measure Ω)) := by
  refine ⟨fun x ↦ ?_⟩
  change IsProbabilityMeasure (P x : Measure Ω)
  infer_instance

/-- Mixing probability rows against an initial probability gives a probability measure. -/
instance stationaryLaw_isProbabilityMeasure (P : E → ProbabilityMeasure Ω) (π : ProbabilityMeasure E) :
    IsProbabilityMeasure (stationaryLaw P π) := by
  dsimp [stationaryLaw]
  infer_instance

/-- The stationary law obtained by mixing the laws `P x` against `π` is exactly the weighted sum
`∑ x, π{x} P x`. -/
theorem stationaryLaw_eq_sum
    (P : E → ProbabilityMeasure Ω) (π : ProbabilityMeasure E) :
    stationaryLaw P π =
      Measure.sum fun x ↦ ((π : Measure E) ({x} : Set E)) • (P x : Measure Ω) := by
  simpa [stationaryLaw] using!
    (Measure.comp_eq_sum_of_countable :
      ((Kernel.ofFunOfCountable fun x ↦ (P x : Measure Ω)) : Kernel E Ω) ∘ₘ (π : Measure E) =
        Measure.sum fun x ↦ ((π : Measure E) ({x} : Set E)) •
          (Kernel.ofFunOfCountable fun x ↦ (P x : Measure Ω)) x)

variable {p : E → E → ℝ≥0∞} {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
variable [IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X]

/-- Pulling a shifted path event back along the trajectory map is the
same as pulling back the explicit shifted trajectory event. -/
private lemma trajectoryPreimage_iterateTail_eq_futurePathPreimage
    (n : ℕ) (B : Set (ℕ → E)) :
    (fun ω : Ω ↦ fun k : ℕ ↦ X k ω) ⁻¹' ((Stream'.tail^[n]) ⁻¹' B) =
      (fun ω : Ω ↦ fun k : ℕ ↦ X (n + k) ω) ⁻¹' B := by
  -- Proof comment: `Stream'.tail^[n]` drops the first `n` coordinates, while `futurePath X n`
  -- records exactly the shifted realization `k ↦ X (n + k)`.
  ext ω
  change ((Stream'.tail^[n]) (fun k : ℕ ↦ X k ω)) ∈ B ↔ (fun k : ℕ ↦ X (n + k) ω) ∈ B
  simpa using! congrArg (fun f : ℕ → E => f ∈ B)
    (funext fun k ↦ Stream'.iterate_tail_apply (fun j : ℕ ↦ X j ω) n k)

/-- The trajectory law obtained by pushing the mixture `stationaryLaw P π` forward along
`ω ↦ (n ↦ X n ω)`. -/
@[expose] def stationaryProcessPathLaw (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E)
    [IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X]
    (π : ProbabilityMeasure E) : ProbabilityMeasure (ℕ → E) :=
  ⟨Measure.map (fun ω : Ω ↦ fun n : ℕ ↦ X n ω) (stationaryLaw P π),
    Measure.isProbabilityMeasure_map
      (measurable_pi_lambda _ (inferInstance : IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X).measurable_process).aemeasurable⟩

/-- The canonical path-space law is, by definition, the pushforward of `stationaryLaw P π` along
the trajectory map of the process. -/
theorem stationaryProcessPathLaw_def (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E)
    [IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X]
    (π : ProbabilityMeasure E) :
    (stationaryProcessPathLaw (p := p) P X π : Measure (ℕ → E)) =
      Measure.map (fun ω : Ω ↦ fun n : ℕ ↦ X n ω) (stationaryLaw P π) := rfl

/-- Evaluating the stationary path law on a measurable event is the
same as evaluating the stationary realization law on its trajectory preimage. -/
lemma stationaryProcessPathLaw_apply
    (π : ProbabilityMeasure E) {A : Set (ℕ → E)} (hA : MeasurableSet A) :
    (stationaryProcessPathLaw (p := p) P X π : Measure (ℕ → E)) A =
      stationaryLaw P π ((fun ω : Ω ↦ fun n : ℕ ↦ X n ω) ⁻¹' A) := by
  -- Proof comment: unfold the path law once and apply the defining `Measure.map` formula.
  simpa [stationaryProcessPathLaw_def (p := p) P X π] using!
    (Measure.map_apply (μ := stationaryLaw P π)
      (f := fun ω : Ω ↦ fun n : ℕ ↦ X n ω)
      (measurable_pi_lambda _ (inferInstance : IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X).measurable_process) hA)

/-- Shifted path events under the stationary path law can be rewritten
directly as shifted-trajectory events under `stationaryLaw P π`. -/
lemma stationaryPathLaw_tail_mass_eq_future_mass
    (π : ProbabilityMeasure E) (n : ℕ) {B : Set (ℕ → E)} (hB : MeasurableSet B) :
    (stationaryProcessPathLaw (p := p) P X π : Measure (ℕ → E))
        ((Stream'.tail^[n]) ⁻¹' B) =
      stationaryLaw P π ((fun ω : Ω ↦ fun k : ℕ ↦ X (n + k) ω) ⁻¹' B) := by
  -- Proof comment: first rewrite the shifted event by the `Measure.map` definition, then use the
  -- trajectory/future-path pullback identity once and for all.
  have hShift := (Stream'.measurable_tail (α := E)).iterate n hB
  exact (stationaryProcessPathLaw_apply
    (P := P) (X := X) (p := p) π hShift).trans
      (congrArg (stationaryLaw P π)
        (trajectoryPreimage_iterateTail_eq_futurePathPreimage (X := X) (n := n) (B := B)))

/-- The path-law kernel `x ↦ 𝓛_x[(X n)_n]` of the realization. -/
@[expose] def realizationPathKernel (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E)
    [IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X] :
    Kernel E (ℕ → E) :=
  Kernel.ofFunOfCountable fun x ↦
    Measure.map (fun ω : Ω ↦ fun n : ℕ ↦ X n ω) (P x : Measure Ω)

/-- Each realization path-kernel row is the probability pushforward of its starting law. -/
instance realizationPathKernel_isMarkovKernel (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E)
    [IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X] :
    IsMarkovKernel (realizationPathKernel (p := p) P X) := by
  refine ⟨fun x ↦ ?_⟩
  change IsProbabilityMeasure
    (Measure.map (fun ω : Ω ↦ fun n : ℕ ↦ X n ω) (P x : Measure Ω))
  exact Measure.isProbabilityMeasure_map
    (measurable_pi_lambda _ (inferInstance : IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X).measurable_process).aemeasurable

/-- The path-law kernel row at `x` is the pushforward of `P x` along
the trajectory map. -/
@[simp] theorem realizationPathKernel_apply
    (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E)
    [IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X] (x : E) :
    realizationPathKernel (p := p) P X x =
      Measure.map (fun ω : Ω ↦ fun n : ℕ ↦ X n ω) (P x : Measure Ω) := rfl

/-- The time-`n` marginal of the realized path-law kernel is exactly
the original `n`-step transition row. -/
lemma realizationPathKernel_transition
    (x : E) (n : ℕ) :
    transitionKernel (realizationPathKernel (p := p) P X) n x = (discreteMatrixKernel p ^ n) x := by
  let hReal : IsMarkovProcessRealization (fun m : ℕ ↦ discreteMatrixKernel p ^ m) P X :=
    inferInstance
  -- Proof comment: push the path-law kernel forward to coordinate `n` and then reuse the
  -- realization identity for the time-`n` marginal.
  rw [transitionKernel_apply]
  change
    Measure.map (fun y : ℕ → E ↦ y n)
      (Measure.map (fun ω : Ω ↦ fun m : ℕ ↦ X m ω) (P x : Measure Ω)) =
        (discreteMatrixKernel p ^ n) x
  rw [Measure.map_map]
  · simpa using! hReal.transition_eq x n
  · exact measurable_pi_apply n
  · exact measurable_pi_lambda _ (inferInstance : IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X).measurable_process

/-- The process (X) is time-homogeneous Markov with the realized path-law kernel. -/
lemma realizationPathKernel_isTimeHomogeneousMarkovProcess :
    IsTimeHomogeneousMarkovProcess X P (realizationPathKernel (p := p) P X) := by
  let hReal : IsMarkovProcessRealization (fun m : ℕ ↦ discreteMatrixKernel p ^ m) P X :=
    inferInstance
  refine
    { measurable_process := hReal.measurable_process
      initial_state := hReal.initial_singleton
      path_law := ?_
      markov_property := ?_ }
  · intro x
    rfl
  · intro x A hA s t
    -- Proof comment: rewrite the owner-side path-kernel marginal back to the original transition
    -- semigroup before invoking the existing realization Markov property.
    refine (hReal.markov_property x hA s t).trans ?_
    filter_upwards with ω
    rw [realizationPathKernel_transition (p := p) (P := P) (X := X) (x := X s ω) t]

/-- The deterministic-time conditional expectation of a future-path
indicator is the realized path-kernel mass started from the present state. -/
private lemma futurePathIndicator_condexp_eq_realizationPathKernel
    {B : Set (ℕ → E)} (hB : MeasurableSet B) (x : E) (n : ℕ) :
    ((P x : Measure Ω)[fun ω ↦
        Set.indicator B (fun _ ↦ (1 : ℝ)) (fun k : ℕ ↦ X (n + k) ω)
      | generatedFiltrationSpace X n]) =ᵐ[(P x : Measure Ω)]
        fun ω ↦ (realizationPathKernel (p := p) P X (X n ω)).real B := by
  let hReal :
      IsMarkovProcessRealization (fun m : ℕ ↦ discreteMatrixKernel p ^ m) P X :=
    inferInstance
  let g : (ℕ → E) → ℝ := Set.indicator B (fun _ ↦ (1 : ℝ))
  have hg_meas : Measurable g := by
    -- Proof comment: the shifted future-path test function is the measurable indicator of the
    -- measurable event `B`.
    exact Measurable.indicator measurable_const hB
  have hg_bdd : Bornology.IsBounded (Set.range g) := by
    -- Proof comment: an indicator takes only the values `0` and `1`, so its range is bounded.
    simpa [g] using! isBounded_range_indicator_one B
  have hAE :=
    IsTimeHomogeneousMarkovProcess.futurePathFormula_nat X P
      (realizationPathKernel (p := p) P X)
      (hMarkov := realizationPathKernel_isTimeHomogeneousMarkovProcess (p := p) (P := P) (X := X))
      hg_meas hg_bdd n x (Nat.zero_le n)
  -- Proof comment: rewrite the generic kernel integral of the indicator to the corresponding row
  -- mass of the realization path kernel.
  filter_upwards [hAE] with ω hω
  calc
    ((P x : Measure Ω)[fun ω ↦
        Set.indicator B (fun _ ↦ (1 : ℝ)) (fun k : ℕ ↦ X (n + k) ω)
      | generatedFiltrationSpace X n]) ω
        = ((P x : Measure Ω)[fun ω ↦ g (futurePath X n ω) | generatedFiltrationSpace X n]) ω := by
            have hFuture : futurePath X n = (fun ω k ↦ X (n + k) ω) := by
              funext ω k
              exact congrArg (fun j ↦ X j ω) (Nat.add_comm k n)
            rw [hFuture]
    _ = ∫ y, g y ∂(realizationPathKernel (p := p) P X (X n ω)) := hω
    _ = (realizationPathKernel (p := p) P X (X n ω)).real B := by
          simpa [g] using!
            (MeasureTheory.integral_indicator_one
              (μ := realizationPathKernel (p := p) P X (X n ω)) (s := B) hB)

/-- The stationary path law is the path-law kernel mixed against the initial probability
`π`. -/
lemma stationaryProcessPathLaw_eq_comp_realizationPathKernel
    (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E)
    [IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X]
    (π : ProbabilityMeasure E) :
    (stationaryProcessPathLaw (p := p) P X π : Measure (ℕ → E)) =
      realizationPathKernel (p := p) P X ∘ₘ (π : Measure E) := by
  let κpath : Kernel E (ℕ → E) := realizationPathKernel (p := p) P X
  ext B hB
  -- Proof comment: expand the stationary mixture `P_π` state-by-state and identify each row
  -- pushforward with the corresponding row of the path-law kernel.
  calc
    (stationaryProcessPathLaw (p := p) P X π : Measure (ℕ → E)) B
        = stationaryLaw P π ((fun ω : Ω ↦ fun n : ℕ ↦ X n ω) ⁻¹' B) := by
            exact
              stationaryProcessPathLaw_apply
                (P := P) (X := X) (p := p) π hB
    _ = ∑' x : E, (((π : Measure E) ({x} : Set E)) • (P x : Measure Ω))
          ((fun ω : Ω ↦ fun n : ℕ ↦ X n ω) ⁻¹' B) := by
            rw [stationaryLaw_eq_sum, Measure.sum_apply _ ((measurable_pi_lambda _ (inferInstance : IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X).measurable_process) hB)]
    _ = ∑' x : E, (((π : Measure E) ({x} : Set E)) • κpath x) B := by
          refine tsum_congr fun x ↦ ?_
          rw [Measure.smul_apply, Measure.smul_apply]
          congr 1
          simpa [κpath] using!
            (Measure.map_apply (μ := (P x : Measure Ω))
              (f := fun ω : Ω ↦ fun n : ℕ ↦ X n ω)
              (measurable_pi_lambda _ (inferInstance : IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X).measurable_process) hB).symm
    _ = (κpath ∘ₘ (π : Measure E)) B := by
          rw [Measure.comp_eq_sum_of_countable, Measure.sum_apply _ hB]

/-- Under the stationary mixture law, a history event at time `N`
paired with a future-path event integrates the realized path-kernel row mass over that history
event. -/
lemma stationaryLaw_history_future_real_eq_integral
    {π : ProbabilityMeasure E} {N : ℕ} {AΩ : Set Ω}
    (hAΩ : MeasurableSet[generatedFiltrationSpace X N] AΩ)
    {C : Set (ℕ → E)} (hC : MeasurableSet C) :
    (stationaryLaw P π).real (AΩ ∩ (futurePath X N) ⁻¹' C) =
      ∫ ω in AΩ, (realizationPathKernel (p := p) P X (X N ω)).real C ∂stationaryLaw P π := by
  let μ : Measure Ω := stationaryLaw P π
  let futureEvent : Set Ω := (futurePath X N) ⁻¹' C
  let rowMass : Ω → ℝ := fun ω ↦ (realizationPathKernel (p := p) P X (X N ω)).real C
  let leftIndicator : Ω → ℝ := Set.indicator (AΩ ∩ futureEvent) (fun _ ↦ (1 : ℝ))
  let rightIndicator : Ω → ℝ := Set.indicator AΩ rowMass
  let hReal : IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X :=
    inferInstance
  have hgenerated_le : generatedFiltrationSpace X N ≤ ‹MeasurableSpace Ω› := by
    rw [generatedFiltrationSpace_eq_processPrefix_comap X N]
    exact (measurable_processPrefix X hReal.measurable_process N).comap_le
  have hAΩ_ambient : MeasurableSet AΩ := hgenerated_le AΩ hAΩ
  have hfuture_meas : MeasurableSet futureEvent := by
    -- Proof comment: the future event is the preimage of `C` along the measurable shifted-path map.
    simpa [futureEvent] using (measurable_futurePath X hReal.measurable_process N) hC
  have hrowMass_meas : Measurable rowMass := by
    -- Proof comment: row masses of measurable path events vary measurably with the current state.
    exact
      (((realizationPathKernel (p := p) P X).measurable_coe hC).ennreal_toReal).comp
        (hReal.measurable_process N)
  have hrowMass_bound : ∀ ω : Ω, ‖rowMass ω‖ ≤ 1 := by
    intro ω
    have hnonneg : 0 ≤ rowMass ω := MeasureTheory.measureReal_nonneg
    have hle : rowMass ω ≤ 1 := by
      simpa [rowMass] using
        (MeasureTheory.measureReal_le_one
          (μ := realizationPathKernel (p := p) P X (X N ω)) (s := C))
    simpa [Real.norm_of_nonneg hnonneg] using hle
  have hrowMass_int {ν : Measure Ω} [IsFiniteMeasure ν] : Integrable rowMass ν := by
    -- Proof comment: the row-mass observable is bounded by `1`, so it is integrable under every
    -- finite measure appearing in this stationary-law calculation.
    refine Integrable.of_bound hrowMass_meas.aestronglyMeasurable 1 ?_
    exact Filter.Eventually.of_forall hrowMass_bound
  have hleftIndicator_int_μ : Integrable leftIndicator μ := by
    simpa [leftIndicator] using
      (integrable_const (1 : ℝ)).indicator (hAΩ_ambient.inter hfuture_meas)
  have hrightIndicator_int_μ : Integrable rightIndicator μ := by
    simpa [rightIndicator] using (hrowMass_int (ν := μ)).indicator hAΩ_ambient
  have hterm :
      ∀ x : E,
        ∫ ω, leftIndicator ω ∂(P x : Measure Ω) =
          ∫ ω, rightIndicator ω ∂(P x : Measure Ω) := by
    intro x
    let μx : Measure Ω := (P x : Measure Ω)
    have hIndicatorInt :
        Integrable (Set.indicator futureEvent (fun _ ↦ (1 : ℝ))) μx := by
      simpa [futureEvent] using (integrable_const (1 : ℝ)).indicator hfuture_meas
    have hmass :
        μx.real (AΩ ∩ futureEvent) = ∫ ω in AΩ, rowMass ω ∂μx := by
      have hcond :
          μx[fun ω ↦ Set.indicator futureEvent (fun _ ↦ (1 : ℝ)) ω
              | generatedFiltrationSpace X N] =ᵐ[μx]
            rowMass := by
        -- Proof comment: specialize the future-path conditional-expectation bridge at the start
        -- state `x` and rewrite it into the local `rowMass` notation.
        have hObs : Set.indicator futureEvent (fun _ ↦ (1 : ℝ)) =
            (fun ω ↦ Set.indicator C (fun _ ↦ (1 : ℝ)) (fun k : ℕ ↦ X (N + k) ω)) := by
          funext ω
          have hFuture : futurePath X N ω = (fun k ↦ X (N + k) ω) := by
            funext k
            exact congrArg (fun j ↦ X j ω) (Nat.add_comm k N)
          change Set.indicator (futurePath X N ⁻¹' C) _ ω = _
          rw [← hFuture]
          by_cases hw : futurePath X N ω ∈ C <;> simp [Set.indicator, hw]
        simp only [hObs]
        exact futurePathIndicator_condexp_eq_realizationPathKernel (p := p) hC x N
      calc
        μx.real (AΩ ∩ futureEvent)
            = ∫ ω in AΩ,
                (μx[fun ω ↦ Set.indicator futureEvent (fun _ ↦ (1 : ℝ)) ω
                  | generatedFiltrationSpace X N]) ω ∂μx := by
                  rw [MeasureTheory.setIntegral_condExp hgenerated_le hIndicatorInt hAΩ,
                    ← MeasureTheory.integral_indicator hAΩ_ambient]
                  simpa [futureEvent, Set.indicator_indicator, Set.inter_assoc,
                    Set.inter_left_comm, Set.inter_comm, smul_eq_mul] using
                    (MeasureTheory.integral_indicator_const
                      (μ := μx) (1 : ℝ) (hAΩ_ambient.inter hfuture_meas)).symm
        _ = ∫ ω in AΩ, rowMass ω ∂μx := by
              exact MeasureTheory.integral_congr_ae hcond.restrict
    -- Proof comment: rewrite both sides as indicator integrals under the start law `P x`.
    calc
      ∫ ω, leftIndicator ω ∂(P x : Measure Ω)
          = μx.real (AΩ ∩ futureEvent) := by
              simpa [leftIndicator] using!
                (MeasureTheory.integral_indicator_one
                  (μ := μx) (s := AΩ ∩ futureEvent)
                  (hAΩ_ambient.inter hfuture_meas))
      _ = ∫ ω in AΩ, rowMass ω ∂μx := hmass
      _ = ∫ ω, rightIndicator ω ∂(P x : Measure Ω) := by
            symm
            simpa [rightIndicator] using
              (MeasureTheory.integral_indicator
                (μ := μx) (f := rowMass) hAΩ_ambient)
  -- Proof comment: expand the stationary mixture state-by-state and use the already-proved
  -- start-law identity on each summand.
  calc
    (stationaryLaw P π).real (AΩ ∩ futureEvent) = ∫ ω, leftIndicator ω ∂μ := by
        symm
        simpa [μ, leftIndicator] using!
          (MeasureTheory.integral_indicator_one
            (μ := μ) (s := AΩ ∩ futureEvent) (hAΩ_ambient.inter hfuture_meas))
    _ =
        ∫ ω, leftIndicator ω
          ∂(Measure.sum fun x ↦ ((π : Measure E) ({x} : Set E)) • (P x : Measure Ω)) := by
            rw [← stationaryLaw_eq_sum (P := P) (π := π)]
    _ =
        ∑' x : E,
          ∫ ω, leftIndicator ω ∂((((π : Measure E) ({x} : Set E)) • (P x : Measure Ω))) := by
            simpa [μ, stationaryLaw_eq_sum (P := P) (π := π)] using
              (MeasureTheory.integral_sum_measure
                (μ := fun x ↦ ((π : Measure E) ({x} : Set E)) • (P x : Measure Ω))
                (f := leftIndicator)
                (by simpa [μ, stationaryLaw_eq_sum (P := P) (π := π)] using hleftIndicator_int_μ))
    _ =
        ∑' x : E,
          ((π : Measure E) ({x} : Set E)).toReal *
            ∫ ω, leftIndicator ω ∂(P x : Measure Ω) := by
              refine tsum_congr fun x ↦ ?_
              simpa [smul_eq_mul] using
                (MeasureTheory.integral_smul_measure
                  (f := leftIndicator) (((π : Measure E) ({x} : Set E))) (μ := (P x : Measure Ω)))
    _ =
        ∑' x : E,
          ((π : Measure E) ({x} : Set E)).toReal *
            ∫ ω, rightIndicator ω ∂(P x : Measure Ω) := by
              refine tsum_congr fun x ↦ ?_
              rw [hterm x]
    _ =
        ∑' x : E,
          ∫ ω, rightIndicator ω ∂((((π : Measure E) ({x} : Set E)) • (P x : Measure Ω))) := by
              refine tsum_congr fun x ↦ ?_
              symm
              simpa [smul_eq_mul] using
                (MeasureTheory.integral_smul_measure
                  (f := rightIndicator) (((π : Measure E) ({x} : Set E))) (μ := (P x : Measure Ω)))
    _ =
        ∫ ω, rightIndicator ω
          ∂(Measure.sum fun x ↦ ((π : Measure E) ({x} : Set E)) • (P x : Measure Ω)) := by
            symm
            simpa [μ, stationaryLaw_eq_sum (P := P) (π := π)] using
              (MeasureTheory.integral_sum_measure
                (μ := fun x ↦ ((π : Measure E) ({x} : Set E)) • (P x : Measure Ω))
                (f := rightIndicator)
                (by simpa [μ, stationaryLaw_eq_sum (P := P) (π := π)] using
                  hrightIndicator_int_μ))
    _ = ∫ ω, rightIndicator ω ∂μ := by
          simpa [μ, stationaryLaw_eq_sum (P := P) (π := π)]
    _ = ∫ ω in AΩ, rowMass ω ∂μ := by
          simpa [μ, rightIndicator] using
            (MeasureTheory.integral_indicator (μ := μ) (f := rowMass) hAΩ_ambient)

/-- Future-path event probabilities are kernel averages of the realized
path-law masses. -/
private lemma futurePathEvent_real_eq_kernelAverage
    {B : Set (ℕ → E)} (hB : MeasurableSet B) (x : E) (n : ℕ) :
    (P x : Measure Ω).real ((fun ω : Ω ↦ fun k : ℕ ↦ X (n + k) ω) ⁻¹' B) =
      ∫ y, (realizationPathKernel (p := p) P X y).real B
        ∂((discreteMatrixKernel p ^ n) x) := by
  let μ : Measure Ω := (P x : Measure Ω)
  let futureEvent : Set Ω := (fun ω : Ω ↦ fun k : ℕ ↦ X (n + k) ω) ⁻¹' B
  let g : E → ℝ := fun y ↦ (realizationPathKernel (p := p) P X y).real B
  have hReal : IsMarkovProcessRealization (fun m : ℕ ↦ discreteMatrixKernel p ^ m) P X :=
    inferInstance
  have hfuture_meas : MeasurableSet futureEvent := by
    -- Proof comment: the shifted future event is the preimage of `B` along the measurable
    -- shifted-path map.
    exact (measurable_pi_lambda _ fun k ↦ hReal.measurable_process (n + k)) hB
  have hIndicatorInt :
      Integrable (Set.indicator futureEvent (fun _ ↦ (1 : ℝ))) μ := by
    -- Proof comment: an indicator of a measurable event is integrable under the probability law
    -- `P x`.
    exact (integrable_const (1 : ℝ)).indicator hfuture_meas
  have hgenerated_le : generatedFiltrationSpace X n ≤ ‹MeasurableSpace Ω› := by
    -- Proof comment: the deterministic-time history sigma-algebra sits inside the ambient one
    -- because each coordinate of `X` is measurable.
    rw [generatedFiltrationSpace_eq_processPrefix_comap X n]
    exact (measurable_processPrefix X hReal.measurable_process n).comap_le
  have hg_meas : Measurable g := by
    -- Proof comment: row masses of measurable path events vary measurably with the start state.
    exact ((realizationPathKernel (p := p) P X).measurable_coe hB).ennreal_toReal
  let futureCondExp : Ω → ℝ :=
    MeasureTheory.condExp (m := generatedFiltrationSpace X n) μ
      (fun ω ↦ Set.indicator futureEvent (fun _ ↦ (1 : ℝ)) ω)
  calc
    μ.real futureEvent
        = ∫ ω, Set.indicator futureEvent (fun _ ↦ (1 : ℝ)) ω ∂μ := by
            symm
            simpa [futureEvent] using!
              (MeasureTheory.integral_indicator_one (μ := μ) (s := futureEvent) hfuture_meas)
    _ = ∫ ω, futureCondExp ω ∂μ := by
            symm
            exact
              integral_condExp
                (μ := μ)
                (m := generatedFiltrationSpace X n)
                (f := fun ω ↦ Set.indicator futureEvent (fun _ ↦ (1 : ℝ)) ω)
                hgenerated_le
    _ = ∫ ω, g (X n ω) ∂μ := by
          refine MeasureTheory.integral_congr_ae ?_
          simpa [futureEvent, g] using!
            futurePathIndicator_condexp_eq_realizationPathKernel
              (p := p) (P := P) (X := X) hB x n
    _ = ∫ y, g y ∂((discreteMatrixKernel p ^ n) x) := by
          simpa [μ, g] using
            markovRealization_integral_comp_transition_eq
              (p := p) (P := P) (X := X) (g := g) x n

/-- The row mass of a shifted path event under
`realizationPathKernel` is the state-kernel average of the unshifted row masses. -/
lemma realizationPathKernel_iterateTail_real_eq_kernelAverage
    {B : Set (ℕ → E)} (hB : MeasurableSet B) (x : E) (n : ℕ) :
    (realizationPathKernel (p := p) P X x).real ((Stream'.tail^[n]) ⁻¹' B) =
      ∫ y, (realizationPathKernel (p := p) P X y).real B
        ∂((discreteMatrixKernel p ^ n) x) := by
  -- Proof comment: first rewrite the tail event under the path-kernel pushforward as the
  -- corresponding shifted-path event under `P x`.
  calc
    (realizationPathKernel (p := p) P X x).real ((Stream'.tail^[n]) ⁻¹' B)
        = (P x : Measure Ω).real
            ((fun ω : Ω ↦ fun k : ℕ ↦ X k ω) ⁻¹' ((Stream'.tail^[n]) ⁻¹' B)) := by
              simpa [realizationPathKernel_apply] using!
                (MeasureTheory.map_measureReal_apply
                  (μ := (P x : Measure Ω))
                  (f := fun ω : Ω ↦ fun k : ℕ ↦ X k ω)
                  (measurable_pi_lambda _ (inferInstance : IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X).measurable_process)
                  ((Stream'.measurable_tail (α := E)).iterate n hB))
    _ = (P x : Measure Ω).real ((fun ω : Ω ↦ fun k : ℕ ↦ X (n + k) ω) ⁻¹' B) := by
          congr 1
          exact trajectoryPreimage_iterateTail_eq_futurePathPreimage (X := X) (n := n) (B := B)
    _ = ∫ y, (realizationPathKernel (p := p) P X y).real B
          ∂((discreteMatrixKernel p ^ n) x) := by
            exact futurePathEvent_real_eq_kernelAverage
              (p := p) (P := P) (X := X) hB x n

/-- If `π` is invariant for the transition kernel, the stationary path law is invariant under
the one-sided shift. -/
lemma stationaryProcessPathLaw_map_tail_eq_self
    {π : ProbabilityMeasure E}
    (hπ : Kernel.Invariant (discreteMatrixKernel p) (π : Measure E)) :
    Measure.map (fun (s : ℕ → E) k ↦ Stream'.tail s k)
      (stationaryProcessPathLaw (p := p) P X π : Measure (ℕ → E)) =
        stationaryProcessPathLaw (p := p) P X π := by
  let Q : Measure (ℕ → E) := stationaryProcessPathLaw (p := p) P X π
  ext B hB
  let hReal : IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X :=
    inferInstance
  let rowMass : E → ℝ := fun y ↦ (realizationPathKernel (p := p) P X y).real B
  have hrowMass_meas : Measurable rowMass := by
    -- Proof comment: measurable path events give measurable row masses in the starting state.
    exact ((realizationPathKernel (p := p) P X).measurable_coe hB).ennreal_toReal
  have hrowMass_nonneg : 0 ≤ᵐ[(π : Measure E)] rowMass :=
    Filter.Eventually.of_forall fun _ ↦ MeasureTheory.measureReal_nonneg
  have hrowMass_int_pi : Integrable rowMass (π : Measure E) := by
    -- Proof comment: the row-mass observable is bounded by `1`, hence integrable under `π`.
    refine Integrable.of_bound hrowMass_meas.aestronglyMeasurable 1 ?_
    exact Filter.Eventually.of_forall fun y ↦ by
      have hnonneg : 0 ≤ rowMass y := MeasureTheory.measureReal_nonneg
      have hle : rowMass y ≤ 1 := by
        simpa [rowMass] using
          (MeasureTheory.measureReal_le_one
            (μ := realizationPathKernel (p := p) P X y) (s := B))
      simpa [Real.norm_of_nonneg hnonneg] using hle
  have hright_real :
      Q.real B = ∫ y, rowMass y ∂(π : Measure E) := by
    -- Proof comment: unfold the stationary path law as the path-kernel mixture against `π`.
    calc
      Q.real B = ((realizationPathKernel (p := p) P X) ∘ₘ (π : Measure E)).real B := by
          rw [← stationaryProcessPathLaw_eq_comp_realizationPathKernel
            (P := P) (X := X) (p := p) π]
      _ = ∫ y, rowMass y ∂(π : Measure E) := by
          rw [MeasureTheory.measureReal_def, MeasureTheory.Measure.bind_apply hB
            (ProbabilityTheory.Kernel.aemeasurable _)]
          have hlintegral :
              ∫⁻ y, realizationPathKernel (p := p) P X y B ∂(π : Measure E) =
                ENNReal.ofReal (∫ y, rowMass y ∂(π : Measure E)) := by
            calc
              ∫⁻ y, realizationPathKernel (p := p) P X y B ∂(π : Measure E)
                  = ∫⁻ y, ENNReal.ofReal (rowMass y) ∂(π : Measure E) := by
                      refine lintegral_congr_ae ?_
                      filter_upwards with y
                      change
                        realizationPathKernel (p := p) P X y B =
                          ENNReal.ofReal
                            ((realizationPathKernel (p := p) P X y).real B)
                      rw [MeasureTheory.measureReal_def, ENNReal.ofReal_toReal]
                      exact measure_ne_top _ _
              _ = ENNReal.ofReal (∫ y, rowMass y ∂(π : Measure E)) := by
                    symm
                    exact
                      MeasureTheory.ofReal_integral_eq_lintegral_ofReal
                        hrowMass_int_pi hrowMass_nonneg
          rw [hlintegral, ENNReal.toReal_ofReal]
          exact integral_nonneg_of_ae hrowMass_nonneg
  have hleft_real :
      (Measure.map (fun (s : ℕ → E) k ↦ Stream'.tail s k) Q).real B = ∫ y, rowMass y ∂(π : Measure E) := by
    have hX1Law : Measure.map (X 1) (stationaryLaw P π) = (π : Measure E) := by
      ext s hs
      -- Proof comment: expand the stationary start law, identify the one-step marginal on each
      -- start state, and then collapse back with the invariance relation `hπ`.
      calc
        Measure.map (X 1) (stationaryLaw P π) s
            = stationaryLaw P π (X 1 ⁻¹' s) := by
                rw [Measure.map_apply (hReal.measurable_process 1) hs]
        _ =
            ∑' x : E, (((π : Measure E) ({x} : Set E)) • (P x : Measure Ω)) (X 1 ⁻¹' s) := by
              rw [stationaryLaw_eq_sum, Measure.sum_apply _ ((hReal.measurable_process 1) hs)]
        _ =
            ∑' x : E, (((π : Measure E) ({x} : Set E)) • (discreteMatrixKernel p x)) s := by
              refine tsum_congr fun x ↦ ?_
              have htransition :=
                congrArg (fun ν : Measure E ↦ ν s) (hReal.transition_eq x 1)
              rw [Measure.smul_apply]
              exact congrArg (((π : Measure E) ({x} : Set E)) * ·) <| by
                simpa [Measure.map_apply (hReal.measurable_process 1) hs] using htransition
        _ = ((discreteMatrixKernel p) ∘ₘ (π : Measure E)) s := by
              rw [Measure.comp_eq_sum_of_countable, Measure.sum_apply _ hs]
        _ = (π : Measure E) s := by
              exact congrArg (fun ν : Measure E ↦ ν s) hπ.def
    -- Proof comment: rewrite the shifted path-law mass as a stationary history/future event with
    -- trivial history, then collapse the time-`1` marginal back to `π`.
    calc
      (Measure.map (fun (s : ℕ → E) k ↦ Stream'.tail s k) Q).real B = Q.real (Stream'.tail ⁻¹' B) := by
          simpa [Q] using!
            (MeasureTheory.map_measureReal_apply
              (μ := Q) (Stream'.measurable_tail (α := E)) hB)
      _ = (stationaryLaw P π).real ((futurePath X 1) ⁻¹' B) := by
            have hFuture : futurePath X 1 = (fun ω k ↦ X (1 + k) ω) := by
              funext ω k
              exact congrArg (fun j ↦ X j ω) (Nat.add_comm k 1)
            rw [hFuture]
            exact congrArg ENNReal.toReal
              (stationaryPathLaw_tail_mass_eq_future_mass
                (P := P) (X := X) (p := p) π 1 hB)
      _ =
          ∫ ω in (Set.univ : Set Ω), rowMass (X 1 ω) ∂stationaryLaw P π := by
            simpa [rowMass] using
              stationaryLaw_history_future_real_eq_integral
                (P := P) (X := X) (p := p) (π := π) (N := 1)
                (AΩ := (Set.univ : Set Ω)) MeasurableSet.univ hB
      _ = ∫ ω, rowMass (X 1 ω) ∂stationaryLaw P π := by simp
      _ = ∫ y, rowMass y ∂(π : Measure E) := by
            calc
              ∫ ω, rowMass (X 1 ω) ∂stationaryLaw P π
                  = ∫ y, rowMass y ∂(Measure.map (X 1) (stationaryLaw P π)) := by
                      symm
                      exact
                        MeasureTheory.integral_map (hReal.measurable_process 1).aemeasurable
                          hrowMass_meas.aestronglyMeasurable
              _ = ∫ y, rowMass y ∂(π : Measure E) := by
                    rw [hX1Law]
  -- Proof comment: equality of the real masses on every measurable event gives equality of the
  -- finite measures.
  exact
    (MeasureTheory.measureReal_eq_measureReal_iff
      (μ := Measure.map (fun (s : ℕ → E) k ↦ Stream'.tail s k) Q) (ν := Q) (s := B) (t := B)).mp
      (hleft_real.trans hright_real.symm)

/-- Under the stationary mixture law `P_π`, every time marginal `X n`
still has law `π`. -/
lemma stationaryLaw_map_process_eq_invariant
    {π : ProbabilityMeasure E}
    (hπ : Kernel.Invariant (discreteMatrixKernel p) (π : Measure E)) :
    ∀ n : ℕ, Measure.map (X n) (stationaryLaw P π) = (π : Measure E) := by
  let hReal : IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X :=
    inferInstance
  intro n
  have hπn :
      Kernel.Invariant (discreteMatrixKernel p ^ n) (π : Measure E) :=
    hπ.pow n
  ext A hA
  -- Proof comment: expand the stationary mixture `P_π`, rewrite each row through the
  -- time-`n` marginal identity, and then collapse back to the invariant measure of the
  -- `n`-step kernel.
  calc
    Measure.map (X n) (stationaryLaw P π) A
        = stationaryLaw P π (X n ⁻¹' A) := by
            rw [Measure.map_apply (hReal.measurable_process n) hA]
    _ =
        ∑' x : E, (((π : Measure E) ({x} : Set E)) • (P x : Measure Ω)) (X n ⁻¹' A) := by
          rw [stationaryLaw_eq_sum, Measure.sum_apply _ ((hReal.measurable_process n) hA)]
    _ =
        ∑' x : E, (((π : Measure E) ({x} : Set E)) • ((discreteMatrixKernel p ^ n) x)) A := by
          refine tsum_congr fun x ↦ ?_
          have htransition :
              (P x : Measure Ω) (X n ⁻¹' A) = ((discreteMatrixKernel p ^ n) x) A := by
            -- Proof comment: evaluate the time-`n` marginal identity on the measurable set `A`.
            simpa [Measure.map_apply (hReal.measurable_process n) hA] using
              congrArg (fun μ : Measure E ↦ μ A) (hReal.transition_eq x n)
          rw [Measure.smul_apply]
          exact congrArg (((π : Measure E) ({x} : Set E)) * ·) htransition
    _ = ((discreteMatrixKernel p ^ n) ∘ₘ (π : Measure E)) A := by
          rw [Measure.comp_eq_sum_of_countable, Measure.sum_apply _ hA]
    _ = (π : Measure E) A := by
          exact congrArg (fun μ : Measure E ↦ μ A) hπn.def

/-- If `π` is invariant for the transition kernel, every coordinate of the stationary path law
has marginal `π`. -/
lemma stationaryProcessPathLaw_map_coordinate_eq_invariant
    {π : ProbabilityMeasure E}
    (hπ : Kernel.Invariant (discreteMatrixKernel p) (π : Measure E))
    (n : ℕ) :
    Measure.map (Function.eval n : (ℕ → E) → E)
      (stationaryProcessPathLaw (p := p) P X π : Measure (ℕ → E)) =
        (π : Measure E) := by
  -- Proof comment: factor the coordinate projection through the trajectory map and reuse the
  -- stationary marginal identity for `stationaryLaw P π`.
  calc
    Measure.map (Function.eval n : (ℕ → E) → E)
        (stationaryProcessPathLaw (p := p) P X π : Measure (ℕ → E))
        =
          Measure.map ((Function.eval n : (ℕ → E) → E) ∘
            (fun ω : Ω ↦ fun k : ℕ ↦ X k ω)) (stationaryLaw P π) := by
              rw [stationaryProcessPathLaw_def (p := p) P X π]
              exact Measure.map_map (measurable_pi_apply n)
                (measurable_pi_lambda _ (inferInstance : IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X).measurable_process)
    _ = Measure.map (X n) (stationaryLaw P π) := by
          rfl
    _ = (π : Measure E) := stationaryLaw_map_process_eq_invariant (P := P) (X := X) (p := p) hπ n

/-- Under the stationary mixture law, the joint singleton event
`{X₀ = x, Xₙ = y}` has mass `π{x} pⁿ(x,y)`. -/
lemma stationaryLaw_zeroTime_nTime_singleton_eq
    {π : ProbabilityMeasure E} (x y : E) (n : ℕ) :
    stationaryLaw P π (X 0 ⁻¹' ({x} : Set E) ∩ X n ⁻¹' ({y} : Set E)) =
      π {x} * ((discreteMatrixKernel p ^ n) x) ({y} : Set E) := by
  classical
  let hReal : IsMarkovProcessRealization (fun m : ℕ ↦ discreteMatrixKernel p ^ m) P X :=
    inferInstance
  let AΩ : Set Ω := X 0 ⁻¹' ({x} : Set E)
  let BΩ : Set Ω := X n ⁻¹' ({y} : Set E)
  have hAΩ_meas : MeasurableSet AΩ :=
    (hReal.measurable_process 0) (measurableSet_singleton x)
  have hBΩ_meas : MeasurableSet BΩ :=
    (hReal.measurable_process n) (measurableSet_singleton y)
  have hPx0 :
      (P x : Measure Ω) AΩ = 1 := by
    simpa [AΩ] using
      hReal.initial_singleton x
  have hPxc : (P x : Measure Ω) AΩᶜ = 0 := by
    simpa [hPx0] using measure_compl (μ := (P x : Measure Ω)) hAΩ_meas
  have hterm :
      ∀ z : E,
        (P z : Measure Ω) (AΩ ∩ BΩ) =
          if z = x then ((discreteMatrixKernel p ^ n) x) ({y} : Set E) else 0 := by
    intro z
    by_cases hz : z = x
    · subst z
      have hdiff_zero : (P x : Measure Ω) (BΩ \ AΩ) = 0 :=
        measure_mono_null (fun ω hω ↦ hω.2) hPxc
      have hinter :
          (P x : Measure Ω) (AΩ ∩ BΩ) = (P x : Measure Ω) BΩ := by
        -- Proof comment: under `P x`, the null exceptional set `AΩᶜ` removes the initial-state
        -- constraint from the joint event.
        have hsplit := measure_inter_add_diff (μ := (P x : Measure Ω)) BΩ hAΩ_meas
        have hsplit' :
            (P x : Measure Ω) (AΩ ∩ BΩ) + (P x : Measure Ω) (BΩ \ AΩ) =
              (P x : Measure Ω) BΩ := by
          simpa [Set.inter_comm] using hsplit
        rw [hdiff_zero, add_zero] at hsplit'
        exact hsplit'
      have htrans :=
        congrArg (fun μ : Measure E ↦ μ ({y} : Set E)) (hReal.transition_eq x n)
      have hBΩ_eq :
          (P x : Measure Ω) BΩ = ((discreteMatrixKernel p ^ n) x) ({y} : Set E) := by
        simpa [BΩ, Measure.map_apply (hReal.measurable_process n) (measurableSet_singleton y)] using
          htrans
      simpa using hinter.trans hBΩ_eq
    · have hAz :
          (P z : Measure Ω) AΩ = 0 := by
        have hInit :=
          congrArg (fun μ : Measure E ↦ μ ({x} : Set E)) (hReal.initial_eq z)
        simpa [AΩ, hz, Measure.map_apply (hReal.measurable_process 0) (measurableSet_singleton x)] using
          hInit
      have hinter_zero : (P z : Measure Ω) (AΩ ∩ BΩ) = 0 :=
        measure_mono_null Set.inter_subset_left hAz
      simpa [hz] using hinter_zero
  -- Proof comment: expand the stationary law into the countable mixture over start states and
  -- collapse the sum to the single contributing start state `x`.
  calc
    stationaryLaw P π (AΩ ∩ BΩ)
        = ∑' z : E, (((π : Measure E) ({z} : Set E)) • (P z : Measure Ω)) (AΩ ∩ BΩ) := by
            rw [stationaryLaw_eq_sum, Measure.sum_apply _ (hAΩ_meas.inter hBΩ_meas)]
    _ =
        ∑' z : E,
          ((π : Measure E) ({z} : Set E)) *
            (if z = x then ((discreteMatrixKernel p ^ n) x) ({y} : Set E) else 0) := by
          refine tsum_congr fun z ↦ ?_
          rw [Measure.smul_apply]
          simp [hterm z]
    _ = π {x} * ((discreteMatrixKernel p ^ n) x) ({y} : Set E) := by
          rw [tsum_eq_single x]
          · simp
          · intro z hz
            simp [hz]

/-- The stationary path law makes the one-sided shift
`Stream'.tail` measure-preserving. -/
lemma stationary_shift_measurePreserving
    {π : ProbabilityMeasure E}
    (hπ : Kernel.Invariant (discreteMatrixKernel p) π.toMeasure) :
    MeasurePreserving (fun (s : ℕ → E) k ↦ Stream'.tail s k)
      (stationaryProcessPathLaw (p := p) P X π : Measure (ℕ → E))
      (stationaryProcessPathLaw (p := p) P X π : Measure (ℕ → E)) := by
  -- Proof comment: measurability is canonical for `Stream'.tail`, and stationarity of the path
  -- law was already proved as equality of pushed-forward measures.
  refine ⟨Stream'.measurable_tail (α := E), ?_⟩
  exact stationaryProcessPathLaw_map_tail_eq_self (P := P) (X := X) (p := p) hπ

/-- The stationary path-law mass of a measurable event is the
`π`-average of the realized path-kernel row masses of that event. -/
lemma stationaryProcessPathLaw_real_eq_integral
    {π : ProbabilityMeasure E} {B : Set (ℕ → E)} (hB : MeasurableSet B) :
    (stationaryProcessPathLaw (p := p) P X π : Measure (ℕ → E)).real B =
      ∫ y, (realizationPathKernel (p := p) P X y).real B ∂(π : Measure E) := by
  -- Proof comment: rewrite the stationary path law as the mixture of the path-kernel rows and
  -- then evaluate that mixture on the measurable event `B`.
  rw [stationaryProcessPathLaw_eq_comp_realizationPathKernel (P := P) (X := X) (p := p) π]
  simpa using
    (Measure.comp_restrictMap_real_eq_setIntegral
      (realizationPathKernel (p := p) P X) (π : Measure E)
      (Y := fun y : E ↦ y) measurable_id (B := Set.univ) (A := B) MeasurableSet.univ hB)

end ProbabilityTheory

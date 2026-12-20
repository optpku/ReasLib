/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Kernel.Matrix.Moments
public import ReasLib.Probability.Process.Markov.OneStep
public import ReasLib.Probability.Process.PartialSum
public import ReasLib.Probability.Martingale.SquareVariation
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Tactic.Ring

/-!
# Drift compensation for matrix Markov chains

For a stochastic matrix with at most three states in each row support,
the conditional expectation of a next-state observable is its integral
against the current row. From a deterministic starting state, subtracting
the accumulated row drift from the real-valued chain gives a martingale.
Its predictable square variation sums the row variances along the path.
Requiring this representation under every deterministic start determines
the variance density pointwise.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 17.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal ProbabilityTheory

noncomputable section

universe u v

namespace ProbabilityTheory

variable {Ω : Type u} [mΩ : MeasurableSpace Ω]
variable {E : Type v}

section

variable [MeasurableSpace E] [DiscreteMeasurableSpace E] [Coe E ℝ]

/-- The compensated process obtained by subtracting the accumulated drift from the real-valued
chain `X`, written using the partial-sum process on the drift observable `transitionDrift p`.
-/
@[expose] def compensatedTransitionProcess (p : E → E → ℝ≥0∞) (X : ℕ → Ω → E) : ℕ → Ω → ℝ :=
  fun n ω ↦
    (X n ω : ℝ) - partialSum (fun n ↦ transitionDrift p ∘ X n) n ω

/-- The compensated increment is the next state minus the conditional
row mean. -/
theorem compensatedTransitionProcess_increment_eq
    (p : E → E → ℝ≥0∞) (X : ℕ → Ω → E) (n : ℕ) :
    (fun ω ↦ compensatedTransitionProcess p X (n + 1) ω -
        compensatedTransitionProcess p X n ω) =
      fun ω ↦ (X (n + 1) ω : ℝ) - transitionNextStateMean p (X n ω) := by
  funext ω
  -- Proof comment: expanding the partial sums at times `n + 1` and `n` leaves exactly the new
  -- drift term, which is `transitionNextStateMean p (X n ω) - X n ω`.
  simp [compensatedTransitionProcess, transitionDrift, partialSum, Finset.sum_range_succ]
  ring

end

section

variable [MeasurableSpace E] [DiscreteMeasurableSpace E]
variable {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
variable {p : E → E → ℝ≥0∞}
variable [IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X]

/-- A realized chain is adapted to its own process filtration. -/
private theorem adapted_processFiltration_of_realization
    (hReal : IsMarkovProcessRealization
      (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X := inferInstance) :
    Adapted (processFiltration X) X := by
  intro n
  -- Proof comment: the time-`n` coordinate belongs both to the ambient sigma-algebra and to the
  -- `n`th generator in the process filtration definition.
  apply measurable_iff_comap_le.2
  rw [processFiltration_apply]
  exact le_inf (hReal.measurable_process n).comap_le (present_le_generatedFiltrationSpace X n)

/-- On a time-`n` history event, the restricted law of `X (n + 1)`
is the discrete-kernel average of the restricted law of `X n`. -/
private lemma restrictMap_next_eq_discreteKernelComp_of_history
    (hp : IsStochasticMatrix p) (x : E) (n : ℕ) {s : Set Ω}
    (hs : MeasurableSet[processFiltration X n] s) :
    ((P x : Measure Ω).restrict s).map (X (n + 1)) =
      (discreteMatrixKernel p) ∘ₘ (((P x : Measure Ω).restrict s).map (X n)) := by
  have hReal : IsMarkovProcessRealization
      (fun k : ℕ ↦ discreteMatrixKernel p ^ k) P X := inferInstance
  have hX_meas := hReal.measurable_process
  have hfiltration : processFiltration X n = generatedFiltrationSpace X n := by
    rw [processFiltration_apply]
    exact inf_eq_right.mpr (generatedFiltrationSpace_le_ambient X hX_meas n)
  rw [hfiltration] at hs
  refine @restrictMap_succ_eq_kernelComp_of_oneStep E _ Ω _
    (discreteMatrixKernel p) (discreteMatrixKernel_isMarkovKernel p hp)
    P X hX_meas ?_ x n s hs
  intro y A hA k
  simpa only [Nat.add_comm 1 k, pow_one] using hReal.markov_property y hA k 1

variable [Countable E]

/-- For every fixed start state `x`, the time-`n` state `X n` is
almost surely contained in a finite reachable set built from the three-point support hypothesis. -/
private theorem reachableStates_finite_ae
    (hp : IsStochasticMatrix p) (h_support : HasAtMostThreePointStepSupport p) (x : E)
    (h_start : (P x : Measure Ω).map (X 0) = Measure.dirac x) :
    ∀ n : ℕ, ∃ s : Finset E, ∀ᵐ ω ∂ (P x : Measure Ω), X n ω ∈ s := by
  classical
  let μ : Measure Ω := (P x : Measure Ω)
  let hReal :
      IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X := inferInstance
  intro n
  induction n with
  | zero =>
      refine ⟨{x}, ?_⟩
      have hSingleton :
          ∀ᵐ y ∂ Measure.dirac x, y ∈ ({x} : Finset E) := by
        simp
      have hSetMeas : MeasurableSet {y : E | y ∈ ({x} : Finset E)} := MeasurableSet.of_discrete
      -- Proof comment: the deterministic start law pushes the singleton support back to the
      -- underlying realization.
      have hMap :
          ∀ᵐ y ∂ (P x : Measure Ω).map (X 0), y ∈ ({x} : Finset E) := by
        rw [h_start]
        exact hSingleton
      exact (MeasureTheory.ae_map_iff (hReal.measurable_process 0).aemeasurable hSetMeas).1 hMap
  | succ n ih =>
      rcases ih with ⟨s, hsAE⟩
      let stepSupport : E → Finset E := fun y ↦
        let a := Classical.choose (h_support y)
        let hbc := Classical.choose_spec (h_support y)
        let b := Classical.choose hbc
        let hc := Classical.choose_spec hbc
        let c := Classical.choose hc
        {a, b, c}
      let t : Finset E :=
        s.biUnion stepSupport
      have hX_adapted : Adapted (processFiltration X) X :=
        adapted_processFiltration_of_realization (P := P) (X := X) (p := p)
      let B : Set Ω := {ω | X n ω ∈ s}
      have hB_meas : MeasurableSet[processFiltration X n] B := by
        -- Proof comment: the reachable-set event only depends on the present state `X n`.
        change MeasurableSet[processFiltration X n] ((X n) ⁻¹' {y : E | y ∈ s})
        simpa [B] using
          (hX_adapted n) (MeasurableSet.of_discrete : MeasurableSet {y : E | y ∈ s})
      have hμ_restrict : μ.restrict B = μ := Measure.restrict_eq_self_of_ae_mem hsAE
      have hXn_restrict :
          ∀ᵐ ω ∂ μ.restrict B, X n ω ∈ s := by
        refine (ae_restrict_iff' (((processFiltration X).le n) B hB_meas)).2 ?_
        exact Filter.Eventually.of_forall fun ω hω ↦ hω
      let ν : Measure E := ((μ.restrict B).map (X n))
      have hSetMeas : MeasurableSet {y : E | y ∈ s} := MeasurableSet.of_discrete
      have hν_support : ∀ᵐ y ∂ ν, y ∈ s := by
        exact (MeasureTheory.ae_map_iff (hReal.measurable_process n).aemeasurable hSetMeas).2
          hXn_restrict
      have hBad_zero :
          ((discreteMatrixKernel p) ∘ₘ ν) {y : E | y ∉ t} = 0 := by
        have hBad_meas : MeasurableSet {y : E | y ∉ t} := MeasurableSet.of_discrete
        rw [Measure.bind_apply hBad_meas (ProbabilityTheory.Kernel.aemeasurable _)]
        calc
          ∫⁻ y, discreteMatrixKernel p y {z : E | z ∉ t} ∂ν = ∫⁻ y, 0 ∂ν := by
            refine lintegral_congr_ae ?_
            filter_upwards [hν_support] with y hy
            have hrow :
                ∀ z : E, p y z ≠ 0 → z ∈ t := by
              intro z hpz
              let a := Classical.choose (h_support y)
              let hbc := Classical.choose_spec (h_support y)
              let b := Classical.choose hbc
              let hc := Classical.choose_spec hbc
              let c := Classical.choose hc
              have hz : z = a ∨ z = b ∨ z = c := by
                exact (Classical.choose_spec hc) z hpz
              refine Finset.mem_biUnion.2 ?_
              refine ⟨y, hy, ?_⟩
              simp [stepSupport, a, b, c, hz]
            have hrowAE : ∀ᵐ z ∂ discreteMatrixKernel p y, z ∈ t :=
              ae_mem_discreteMatrixKernel_of_support (p := p) y MeasurableSet.of_discrete hrow
            have hrowZero : discreteMatrixKernel p y {z : E | z ∉ t} = 0 := by
              simpa using (ae_iff.1 hrowAE)
            exact hrowZero
          _ = 0 := by simp
      have hNext_map :
          ((μ.restrict B).map (X (n + 1))) = (discreteMatrixKernel p) ∘ₘ ν := by
        simpa [ν] using
          restrictMap_next_eq_discreteKernelComp_of_history
            (P := P) (X := X) (p := p) hp x n hB_meas
      have hNext_support_map :
          ∀ᵐ y ∂ ((μ.restrict B).map (X (n + 1))), y ∈ t := by
        rw [hNext_map, ae_iff]
        simpa using hBad_zero
      have hTMeas : MeasurableSet {y : E | y ∈ t} := MeasurableSet.of_discrete
      have hNext_support :
          ∀ᵐ ω ∂ μ.restrict B, X (n + 1) ω ∈ t := by
        exact
          (MeasureTheory.ae_map_iff (hReal.measurable_process (n + 1)).aemeasurable hTMeas).1
            hNext_support_map
      refine ⟨t, ?_⟩
      -- Proof comment: the previous reachable event has full mass, so the restricted next-step
      -- support statement upgrades back to the original start law.
      simpa [μ, B, hμ_restrict] using hNext_support

/-- Fixed-time sampled observables `g (X n)` are integrable because
the reachable state set at time `n` is finite under the deterministic start law. -/
private theorem integrable_comp_process_of_reachableStates
    (hp : IsStochasticMatrix p) (h_support : HasAtMostThreePointStepSupport p)
    (x : E) (h_start : (P x : Measure Ω).map (X 0) = Measure.dirac x) (n : ℕ) (g : E → ℝ) :
    Integrable (fun ω ↦ g (X n ω)) (P x : Measure Ω) := by
  classical
  let hReal :
      IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X := inferInstance
  rcases reachableStates_finite_ae (P := P) (X := X) (p := p) hp h_support x h_start n with
    ⟨s, hsAE⟩
  let valueRange : Set ℝ := Set.range fun y : {z // z ∈ s} ↦ g y.1
  have hValueRangeBounded : Bornology.IsBounded valueRange := by
    simpa [valueRange] using (Set.toFinite valueRange).isBounded
  obtain ⟨C, hC⟩ := hValueRangeBounded.exists_norm_le
  refine Integrable.mono' (integrable_const C)
    ((Measurable.of_discrete.comp (hReal.measurable_process n)).aestronglyMeasurable) ?_
  -- Proof comment: on the almost-surely finite reachable set, the sampled observable takes only
  -- finitely many values, hence is uniformly bounded.
  filter_upwards [hsAE] with ω hω
  exact hC (g (X n ω)) ⟨⟨X n ω, hω⟩, rfl⟩

/-- For a matrix chain with three-point row support and a deterministic start, the conditional
expectation of a real observable of the next state given the current history is its integral
against the current transition row. -/
theorem condExp_next_eq_rowIntegral_of_threePointSupport
    (hp : IsStochasticMatrix p) (h_support : HasAtMostThreePointStepSupport p)
    (x : E) (h_start : (P x : Measure Ω).map (X 0) = Measure.dirac x)
    (n : ℕ) (g : E → ℝ) :
    (P x : Measure Ω)[fun ω ↦ g (X (n + 1) ω) | (processFiltration X) n] =ᵐ[(P x : Measure Ω)]
      fun ω ↦ ∫ y, g y ∂ discreteMatrixKernel p (X n ω) := by
  let rowIntegral : E → ℝ := fun z ↦ ∫ y, g y ∂ discreteMatrixKernel p z
  let μ : Measure Ω := (P x : Measure Ω)
  change μ[fun ω ↦ g (X (n + 1) ω) | (processFiltration X) n] =ᵐ[μ] fun ω ↦ rowIntegral (X n ω)
  let hReal :
      IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X := inferInstance
  have hX_adapted : Adapted (processFiltration X) X :=
    adapted_processFiltration_of_realization (P := P) (X := X) (p := p)
  have hNextInt :
      Integrable (fun ω ↦ g (X (n + 1) ω)) μ :=
    integrable_comp_process_of_reachableStates
      (P := P) (X := X) (p := p) hp h_support x h_start (n + 1) g
  have hMeanInt :
      Integrable (fun ω ↦ rowIntegral (X n ω)) μ :=
    integrable_comp_process_of_reachableStates
      (P := P) (X := X) (p := p) hp h_support x h_start n rowIntegral
  have hMeanMeas :
      AEStronglyMeasurable[(processFiltration X) n] (fun ω ↦ rowIntegral (X n ω)) μ := by
    exact
      (((Measurable.of_discrete : Measurable rowIntegral).comp
        (hX_adapted n)).aestronglyMeasurable)
  -- Proof comment: identify the conditional expectation by matching its set integrals on every
  -- history event and transporting the restricted next-step law through the discrete kernel.
  refine
    (MeasureTheory.ae_eq_condExp_of_forall_setIntegral_eq ((processFiltration X).le n) hNextInt
      (fun (B : Set Ω) _ _ ↦ hMeanInt.integrableOn) (fun (B : Set Ω) hB _ ↦ ?_) hMeanMeas).symm
  let ν : Measure E := ((μ.restrict B).map (X n))
  have hNextMap :
      ((μ.restrict B).map (X (n + 1))) = (discreteMatrixKernel p) ∘ₘ ν := by
    simpa [ν] using
      restrictMap_next_eq_discreteKernelComp_of_history
        (P := P) (X := X) (p := p) hp x n hB
  have hNextRestrictInt :
      Integrable g (((μ.restrict B).map (X (n + 1)))) := by
    exact
      (MeasureTheory.integrable_map_measure
        (μ := μ.restrict B) (f := X (n + 1)) (g := g)
        (Measurable.of_discrete.aestronglyMeasurable)
        (hReal.measurable_process (n + 1)).aemeasurable).2 <|
        (hNextInt.restrict)
  have hCurrentMeanInt :
      Integrable rowIntegral ν := by
    exact
      (MeasureTheory.integrable_map_measure
        (μ := μ.restrict B) (f := X n) (g := rowIntegral)
        (Measurable.of_discrete.aestronglyMeasurable) (hReal.measurable_process n).aemeasurable).2 <|
        (hMeanInt.restrict)
  have hCurrentMeanMap :
      ∫ y, rowIntegral y ∂ν =
        ∫ ω in B, rowIntegral (X n ω) ∂μ := by
    change ∫ y, rowIntegral y ∂((μ.restrict B).map (X n)) =
      ∫ ω, rowIntegral (X n ω) ∂(μ.restrict B)
    rw [MeasureTheory.integral_map (hReal.measurable_process n).aemeasurable
      hCurrentMeanInt.aestronglyMeasurable]
  have hNextMapIntegral :
      ∫ y, g y ∂((μ.restrict B).map (X (n + 1))) =
        ∫ ω in B, g (X (n + 1) ω) ∂μ := by
    rw [MeasureTheory.integral_map (hReal.measurable_process (n + 1)).aemeasurable
      hNextRestrictInt.aestronglyMeasurable]
  have hCompInt : Integrable g ((discreteMatrixKernel p) ∘ₘ ν) :=
    hNextMap ▸ hNextRestrictInt
  calc
    ∫ ω in B, rowIntegral (X n ω) ∂μ
        = ∫ y, rowIntegral y ∂ν := hCurrentMeanMap.symm
    _ = ∫ y, ∫ z, g z ∂ discreteMatrixKernel p y ∂ν := by
          rfl
    _ = ∫ y, g y ∂((discreteMatrixKernel p) ∘ₘ ν) := by
          symm
          calc
            ∫ y, g y ∂((discreteMatrixKernel p) ∘ₘ ν)
                =
                  ∫ y, g y ∂(
                    (discreteMatrixKernel p ∘ₖ ProbabilityTheory.Kernel.const Unit ν) ()) := by
                      rw [ProbabilityTheory.Kernel.comp_const,
                        ProbabilityTheory.Kernel.const_apply]
            _ = ∫ y, ∫ z, g z ∂ discreteMatrixKernel p y ∂ν := by
                  exact Kernel.integral_comp (η := discreteMatrixKernel p)
                    (κ := Kernel.const Unit ν) (a := ()) (by simpa [Kernel.comp_const] using hCompInt)
    _ = ∫ y, g y ∂((μ.restrict B).map (X (n + 1))) := by
          rw [hNextMap]
    _ = ∫ ω in B, g (X (n + 1) ω) ∂μ := hNextMapIntegral

variable [Coe E ℝ]

/-- Finite partial sums belong to `L²` once each summand has an
integrable square. -/
private lemma partialSum_memLp_two
    {μ : Measure Ω} {Y : ℕ → Ω → ℝ}
    (hY_meas : ∀ n, Measurable (Y n))
    (hY_sq_int : ∀ n, Integrable (fun ω ↦ (Y n ω) ^ (2 : ℕ)) μ) :
    ∀ n, MemLp (partialSum Y n) 2 μ := by
  intro n
  -- Proof comment: expand the partial sum over `Finset.range n` and sum the `L²` bounds for the
  -- individual terms.
  change MemLp (fun ω ↦ ∑ i ∈ Finset.range n, Y i ω) 2 μ
  exact MeasureTheory.memLp_finsetSum (Finset.range n) fun i _ ↦
    (MeasureTheory.memLp_two_iff_integrable_sq
      ((hY_meas i).stronglyMeasurable.aestronglyMeasurable)).2 (hY_sq_int i)

/-- The compensated chain is square integrable at each fixed time
under the deterministic start law. -/
private lemma compensatedTransitionProcess_memLp_two
    (hp : IsStochasticMatrix p) (h_support : HasAtMostThreePointStepSupport p)
    (x : E) (h_start : (P x : Measure Ω).map (X 0) = Measure.dirac x) :
    ∀ n, MemLp (compensatedTransitionProcess p X n) 2 (P x : Measure Ω) := by
  let μ : Measure Ω := (P x : Measure Ω)
  let hReal :
      IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X := inferInstance
  let driftTerms : ℕ → Ω → ℝ := fun n ↦ transitionDrift p ∘ X n
  have hXMemLp : ∀ n, MemLp (fun ω ↦ (X n ω : ℝ)) 2 μ := by
    intro n
    have hXsqInt :
        Integrable (fun ω ↦ (X n ω : ℝ) ^ (2 : ℕ)) μ :=
      integrable_comp_process_of_reachableStates
        (P := P) (X := X) (p := p) hp h_support x h_start n
        (fun y ↦ (y : ℝ) ^ (2 : ℕ))
    exact
      (MeasureTheory.memLp_two_iff_integrable_sq
        (((Measurable.of_discrete : Measurable (fun y : E ↦ (y : ℝ))).comp
          (hReal.measurable_process n)).stronglyMeasurable.aestronglyMeasurable)).2
        hXsqInt
  have hDriftTermsMeas : ∀ n, Measurable (driftTerms n) := by
    intro n
    simpa [driftTerms] using
      ((Measurable.of_discrete : Measurable (transitionDrift p)).comp
        (hReal.measurable_process n))
  have hDriftSqInt :
      ∀ n, Integrable (fun ω ↦ (driftTerms n ω) ^ (2 : ℕ)) μ := by
    intro n
    simpa [driftTerms] using
      integrable_comp_process_of_reachableStates
        (P := P) (X := X) (p := p) hp h_support x h_start n
        (fun y ↦ (transitionDrift p y) ^ (2 : ℕ))
  have hDriftPartialMemLp :
      ∀ n, MemLp (partialSum driftTerms n) 2 μ :=
    partialSum_memLp_two hDriftTermsMeas hDriftSqInt
  intro n
  -- Proof comment: subtract the `L²` drift partial sum from the `L²` state observable.
  exact (hXMemLp n).sub (hDriftPartialMemLp n)

/-- For a countable real-valued state space with at most three possible next
states from each point, subtracting the accumulated drift `d(X_k)` from the Markov chain produces
a martingale under the start law `P x` concentrated at `x`, and the square variation process of
that compensated chain is the accumulated canonical density coming from the three-point-support
hypothesis. -/
theorem compensatedTransitionProcess_martingale_and_squareVariation
    (hp : IsStochasticMatrix p) (h_support : HasAtMostThreePointStepSupport p) (x : E)
    (h_start : (P x : Measure Ω).map (X 0) = Measure.dirac x) :
    Martingale (compensatedTransitionProcess p X) (processFiltration X) (P x : Measure Ω) ∧
      IsSquareVariationProcess (processFiltration X) (P x : Measure Ω)
        (compensatedTransitionProcess p X)
        (partialSum (fun n ↦ transitionSquareVariationIncrement p ∘ X n)) := by
  let μ : Measure Ω := (P x : Measure Ω)
  let hReal :
      IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X := inferInstance
  let driftTerms : ℕ → Ω → ℝ := fun n ↦ transitionDrift p ∘ X n
  let density : ℕ → Ω → ℝ := fun n ↦ transitionSquareVariationIncrement p ∘ X n
  let driftPartial : ℕ → Ω → ℝ := partialSum driftTerms
  let A : ℕ → Ω → ℝ := partialSum density
  let M : ℕ → Ω → ℝ := compensatedTransitionProcess p X
  have hX_adapted : Adapted (processFiltration X) X :=
    adapted_processFiltration_of_realization (P := P) (X := X) (p := p)
  have hXStrong : ∀ n, StronglyMeasurable[(processFiltration X) n] (fun ω ↦ (X n ω : ℝ)) := by
    intro n
    exact
      (((Measurable.of_discrete : Measurable (fun y : E ↦ (y : ℝ))).comp
        (hX_adapted n)).stronglyMeasurable)
  have hDriftStrong : ∀ n, StronglyMeasurable[(processFiltration X) n] (driftTerms n) := by
    intro n
    exact
      (((Measurable.of_discrete : Measurable (transitionDrift p)).comp
        (hX_adapted n)).stronglyMeasurable)
  have hDensityStrong : ∀ n, StronglyMeasurable[(processFiltration X) n] (density n) := by
    intro n
    exact
      (((Measurable.of_discrete : Measurable (transitionSquareVariationIncrement p)).comp
        (hX_adapted n)).stronglyMeasurable)
  have hDriftTermsMeas : ∀ n, Measurable (driftTerms n) := by
    intro n
    simpa [driftTerms] using
      ((Measurable.of_discrete : Measurable (transitionDrift p)).comp
        (hReal.measurable_process n))
  have hDriftPartialStrong : ∀ n, StronglyMeasurable[(processFiltration X) n] (driftPartial n) := by
    intro n
    induction n with
    | zero =>
        have hzero : driftPartial 0 = 0 := by
          funext ω
          simp [driftPartial, partialSum_apply]
        rw [hzero]
        exact stronglyMeasurable_zero
    | succ n ih =>
        have hStep : driftPartial (n + 1) = driftPartial n + driftTerms n := by
          funext ω
          simp [driftPartial, driftTerms, partialSum, Finset.sum_range_succ]
        rw [hStep]
        exact
          (ih.mono (Filtration.mono (processFiltration X) (Nat.le_succ n))).add
            ((hDriftStrong n).mono (Filtration.mono (processFiltration X) (Nat.le_succ n)))
  have hAStrong : ∀ n, StronglyMeasurable[(processFiltration X) n] (A n) := by
    intro n
    induction n with
    | zero =>
        have hzero : A 0 = 0 := by
          funext ω
          simp [A, partialSum_apply]
        rw [hzero]
        exact stronglyMeasurable_zero
    | succ n ih =>
        have hStep : A (n + 1) = A n + density n := by
          funext ω
          simp [A, density, partialSum, Finset.sum_range_succ]
        rw [hStep]
        exact
          (ih.mono (Filtration.mono (processFiltration X) (Nat.le_succ n))).add
            ((hDensityStrong n).mono (Filtration.mono (processFiltration X) (Nat.le_succ n)))
  have hAAddOneStrong : ∀ n, StronglyMeasurable[(processFiltration X) n] (A (n + 1)) := by
    intro n
    have hStep : A (n + 1) = A n + density n := by
      funext ω
      simp [A, density, partialSum, Finset.sum_range_succ]
    rw [hStep]
    exact (hAStrong n).add (hDensityStrong n)
  have hAPredictable : IsStronglyPredictable (processFiltration X) A :=
    IsStronglyPredictable.of_measurable_add_one (hAStrong 0) hAAddOneStrong
  have hMad : StronglyAdapted (processFiltration X) M := by
    intro n
    -- Proof comment: the compensated chain is the present state minus the predictable drift sum,
    -- and both terms are measurable with respect to the current history.
    exact (hXStrong n).sub (hDriftPartialStrong n)
  have hMint : ∀ n, Integrable (M n) μ := by
    intro n
    exact
      (compensatedTransitionProcess_memLp_two
        (P := P) (X := X) (p := p) hp h_support x h_start n).integrable (by norm_num)
  have hCondZero :
      ∀ n, μ[fun ω ↦ M (n + 1) ω - M n ω | (processFiltration X) n] =ᵐ[μ] 0 := by
    intro n
    have hNextInt :
        Integrable (fun ω ↦ (X (n + 1) ω : ℝ)) μ :=
      integrable_comp_process_of_reachableStates
        (P := P) (X := X) (p := p) hp h_support x h_start (n + 1) fun y ↦ (y : ℝ)
    have hMeanInt :
        Integrable (fun ω ↦ transitionNextStateMean p (X n ω)) μ :=
      integrable_comp_process_of_reachableStates
        (P := P) (X := X) (p := p) hp h_support x h_start n
          (transitionNextStateMean p)
    have hMeanStrong :
        StronglyMeasurable[(processFiltration X) n] (fun ω ↦ transitionNextStateMean p (X n ω)) := by
      exact
        (((Measurable.of_discrete : Measurable (transitionNextStateMean p)).comp
          (hX_adapted n)).stronglyMeasurable)
    -- Proof comment: rewrite the compensated increment into the row-mean normal form, then use
    -- the one-step conditional expectation formula and measurability of the row mean.
    calc
      μ[fun ω ↦ M (n + 1) ω - M n ω | (processFiltration X) n] =ᵐ[μ]
          μ[fun ω ↦ (X (n + 1) ω : ℝ) - transitionNextStateMean p (X n ω) | (processFiltration X) n] := by
            exact
              condExp_congr_ae <|
                Filter.EventuallyEq.of_eq
                  (compensatedTransitionProcess_increment_eq (p := p) (X := X) n)
      _ =ᵐ[μ]
          μ[fun ω ↦ (X (n + 1) ω : ℝ) | (processFiltration X) n] -
            μ[fun ω ↦ transitionNextStateMean p (X n ω) | (processFiltration X) n] := by
              exact condExp_sub hNextInt hMeanInt ((processFiltration X) n)
      _ =ᵐ[μ]
          (fun ω ↦ transitionNextStateMean p (X n ω)) -
            μ[fun ω ↦ transitionNextStateMean p (X n ω) | (processFiltration X) n] := by
              exact
                (condExp_next_eq_rowIntegral_of_threePointSupport
                  (P := P) (X := X) (p := p) hp h_support x h_start n (fun y ↦ (y : ℝ))).sub
                  Filter.EventuallyEq.rfl
      _ =ᵐ[μ]
          (fun ω ↦ transitionNextStateMean p (X n ω)) -
            (fun ω ↦ transitionNextStateMean p (X n ω)) := by
              refine Filter.EventuallyEq.rfl.sub ?_
              exact Filter.EventuallyEq.of_eq
                (MeasureTheory.condExp_of_stronglyMeasurable
                  ((processFiltration X).le n) hMeanStrong hMeanInt)
      _ =ᵐ[μ] 0 := by
            simp
  have hMmart : Martingale M (processFiltration X) μ :=
    MeasureTheory.martingale_of_condExp_sub_eq_zero_nat hMad hMint hCondZero
  have hMsq : ∀ n, Integrable (fun ω ↦ M n ω ^ (2 : ℕ)) μ := by
    intro n
    exact
      (compensatedTransitionProcess_memLp_two
        (P := P) (X := X) (p := p) hp h_support x h_start n).integrable_sq
  have hDensityInt : ∀ n, Integrable (density n) μ := by
    intro n
    exact integrable_comp_process_of_reachableStates
      (P := P) (X := X) (p := p) hp h_support x h_start n (transitionSquareVariationIncrement p)
  have hAint : ∀ n, Integrable (A n) μ := by
    intro n
    -- Proof comment: the predictable quadratic-variation candidate is a finite sum of integrable
    -- one-step density terms.
    change Integrable (fun ω ↦ ∑ i ∈ Finset.range n, density i ω) μ
    exact integrable_finsetSum (Finset.range n) fun i _ ↦ hDensityInt i
  have hMSquareStrong :
      ∀ n, StronglyMeasurable[(processFiltration X) n] (fun ω ↦ M n ω ^ (2 : ℕ)) := by
    intro n
    simp only [pow_two]
    exact (hMad n).mul (hMad n)
  have hMadiff :
      StronglyAdapted (processFiltration X) (fun n ω ↦ M n ω ^ (2 : ℕ) - A n ω) := by
    intro n
    exact (hMSquareStrong n).sub (hAStrong n)
  have hSqIncrementCond :
      ∀ n, μ[fun ω ↦ (M (n + 1) ω - M n ω) ^ (2 : ℕ) | (processFiltration X) n] =ᵐ[μ] density n := by
    intro n
    let Y : Ω → ℝ := fun ω ↦ (X (n + 1) ω : ℝ)
    let mean : Ω → ℝ := fun ω ↦ transitionNextStateMean p (X n ω)
    let cross : Ω → ℝ := fun ω ↦ Y ω * mean ω
    have hYInt : Integrable Y μ := by
      simpa [Y] using
        integrable_comp_process_of_reachableStates
          (P := P) (X := X) (p := p) hp h_support x h_start (n + 1) fun y ↦ (y : ℝ)
    have hYSqInt : Integrable (fun ω ↦ Y ω ^ (2 : ℕ)) μ := by
      simpa [Y] using
        integrable_comp_process_of_reachableStates
          (P := P) (X := X) (p := p) hp h_support x h_start (n + 1)
            (fun y ↦ (y : ℝ) ^ (2 : ℕ))
    have hMeanInt : Integrable mean μ := by
      simpa [mean] using
        integrable_comp_process_of_reachableStates
          (P := P) (X := X) (p := p) hp h_support x h_start n
            (transitionNextStateMean p)
    have hMeanSqInt : Integrable (fun ω ↦ mean ω ^ (2 : ℕ)) μ := by
      simpa [mean] using
        integrable_comp_process_of_reachableStates
          (P := P) (X := X) (p := p) hp h_support x h_start n
            (fun y ↦ transitionNextStateMean p y ^ (2 : ℕ))
    have hYLp : MemLp Y 2 μ := by
      exact
        (MeasureTheory.memLp_two_iff_integrable_sq
          (((Measurable.of_discrete : Measurable (fun y : E ↦ (y : ℝ))).comp
            (hReal.measurable_process (n + 1))).stronglyMeasurable.aestronglyMeasurable)).2
          hYSqInt
    have hMeanStrong : StronglyMeasurable[(processFiltration X) n] mean := by
      exact
        (((Measurable.of_discrete : Measurable (transitionNextStateMean p)).comp
          (hX_adapted n)).stronglyMeasurable)
    have hMeanLp : MemLp mean 2 μ := by
      exact
        (MeasureTheory.memLp_two_iff_integrable_sq
          ((hMeanStrong.mono ((processFiltration X).le n)).aestronglyMeasurable)).2
          hMeanSqInt
    have hCrossInt : Integrable cross μ := hYLp.integrable_mul hMeanLp
    have hMeanSqStrong : StronglyMeasurable[(processFiltration X) n] (fun ω ↦ mean ω ^ (2 : ℕ)) := by
      simp only [pow_two]
      exact hMeanStrong.mul hMeanStrong
    have hYSqMinusCrossInt :
        Integrable (fun ω ↦ Y ω ^ (2 : ℕ) - ((2 : ℝ) • cross) ω) μ := by
      exact hYSqInt.sub (hCrossInt.const_mul 2)
    -- Proof comment: expand the centered square, evaluate the three conditional expectations
    -- separately, and then collapse them to the raw second moment minus the squared conditional
    -- mean.
    calc
      μ[fun ω ↦ (M (n + 1) ω - M n ω) ^ (2 : ℕ) | (processFiltration X) n] =ᵐ[μ]
          μ[fun ω ↦ (Y ω - mean ω) ^ (2 : ℕ) | (processFiltration X) n] := by
            refine condExp_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
            have hω := congrFun (compensatedTransitionProcess_increment_eq (p := p) (X := X) n) ω
            simpa [Y, mean] using congrArg (fun t : ℝ ↦ t ^ (2 : ℕ)) hω
      _ =ᵐ[μ]
          μ[fun ω ↦ Y ω ^ (2 : ℕ) - ((2 : ℝ) • cross) ω + mean ω ^ (2 : ℕ) | (processFiltration X) n] := by
            refine condExp_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
            simp [cross]
            ring
      _ =ᵐ[μ]
          μ[fun ω ↦ Y ω ^ (2 : ℕ) - ((2 : ℝ) • cross) ω | (processFiltration X) n] +
            μ[fun ω ↦ mean ω ^ (2 : ℕ) | (processFiltration X) n] := by
              exact condExp_add hYSqMinusCrossInt hMeanSqInt ((processFiltration X) n)
      _ =ᵐ[μ]
          (μ[fun ω ↦ Y ω ^ (2 : ℕ) | (processFiltration X) n] - μ[(2 : ℝ) • cross | (processFiltration X) n]) +
            μ[fun ω ↦ mean ω ^ (2 : ℕ) | (processFiltration X) n] := by
              exact (condExp_sub hYSqInt (hCrossInt.const_mul 2) ((processFiltration X) n)).add
                Filter.EventuallyEq.rfl
      _ =ᵐ[μ]
          (μ[fun ω ↦ Y ω ^ (2 : ℕ) | (processFiltration X) n] - (2 : ℝ) • μ[cross | (processFiltration X) n]) +
            μ[fun ω ↦ mean ω ^ (2 : ℕ) | (processFiltration X) n] := by
              exact
                (Filter.EventuallyEq.rfl.sub
                  (MeasureTheory.condExp_smul (μ := μ) (m := (processFiltration X) n) (c := (2 : ℝ))
                    (f := cross))).add
                    Filter.EventuallyEq.rfl
      _ =ᵐ[μ]
          (μ[fun ω ↦ Y ω ^ (2 : ℕ) | (processFiltration X) n] -
              (2 : ℝ) • (μ[Y | (processFiltration X) n] * mean)) +
            μ[fun ω ↦ mean ω ^ (2 : ℕ) | (processFiltration X) n] := by
              exact
                (Filter.EventuallyEq.rfl.sub
                  ((MeasureTheory.condExp_mul_of_stronglyMeasurable_right
                    hMeanStrong hCrossInt hYInt).const_smul (2 : ℝ))).add
                    Filter.EventuallyEq.rfl
      _ =ᵐ[μ]
          (fun ω ↦ transitionNextStateSecondMoment p (X n ω)) -
              (2 : ℝ) •
                ((fun ω ↦ transitionNextStateMean p (X n ω)) * mean) +
            μ[fun ω ↦ mean ω ^ (2 : ℕ) | (processFiltration X) n] := by
              have hMeanCond :
                  (2 : ℝ) • (μ[Y | (processFiltration X) n] * mean) =ᵐ[μ]
                    (2 : ℝ) • ((fun ω ↦ transitionNextStateMean p (X n ω)) * mean) :=
                ((condExp_next_eq_rowIntegral_of_threePointSupport
                  (P := P) (X := X) (p := p) hp h_support x h_start n (fun y ↦ (y : ℝ))).mul
                  Filter.EventuallyEq.rfl).const_smul (2 : ℝ)
              exact
                ((condExp_next_eq_rowIntegral_of_threePointSupport
                  (P := P) (X := X) (p := p) hp h_support x h_start n (fun y ↦ (y : ℝ) ^ 2)).sub hMeanCond).add
                  Filter.EventuallyEq.rfl
      _ =ᵐ[μ]
          (fun ω ↦ transitionNextStateSecondMoment p (X n ω)) -
              (2 : ℝ) •
                ((fun ω ↦ transitionNextStateMean p (X n ω)) * mean) +
            (fun ω ↦ mean ω ^ (2 : ℕ)) := by
              refine Filter.EventuallyEq.rfl.add ?_
              exact Filter.EventuallyEq.of_eq
                (MeasureTheory.condExp_of_stronglyMeasurable
                  ((processFiltration X).le n) hMeanSqStrong hMeanSqInt)
      _ =ᵐ[μ]
          fun ω ↦ transitionNextStateSecondMoment p (X n ω) -
            transitionNextStateMean p (X n ω) ^ (2 : ℕ) := by
              exact Filter.EventuallyEq.of_eq <| by
                funext ω
                simp [mean]
                ring
      _ =ᵐ[μ] density n := by
            exact Filter.EventuallyEq.of_eq <| by
              funext ω
              simp [density, transitionSquareVariationIncrement]
  have hCondZeroSq :
      ∀ n, μ[fun ω ↦ M (n + 1) ω ^ (2 : ℕ) - A (n + 1) ω -
          (M n ω ^ (2 : ℕ) - A n ω) | (processFiltration X) n] =ᵐ[μ] 0 := by
    intro n
    have hAdiff : A (n + 1) - A n = density n := by
      funext ω
      simp [A, density, partialSum, Finset.sum_range_succ]
    have hSqDiffInt :
        Integrable (fun ω ↦ M (n + 1) ω ^ (2 : ℕ) - M n ω ^ (2 : ℕ)) μ :=
      (hMsq (n + 1)).sub (hMsq n)
    have hAdiffInt : Integrable (A (n + 1) - A n) μ := by
      rw [hAdiff]
      exact hDensityInt n
    -- Route correction: compare the compensated square increment with the martingale square
    -- increment and then cancel the predictable density term.
    calc
      μ[fun ω ↦ M (n + 1) ω ^ (2 : ℕ) - A (n + 1) ω -
          (M n ω ^ (2 : ℕ) - A n ω) | (processFiltration X) n] =ᵐ[μ]
          μ[fun ω ↦
              (M (n + 1) ω ^ (2 : ℕ) - M n ω ^ (2 : ℕ)) -
                (A (n + 1) ω - A n ω) | (processFiltration X) n] := by
                refine condExp_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
                ring
      _ =ᵐ[μ]
          μ[fun ω ↦ M (n + 1) ω ^ (2 : ℕ) - M n ω ^ (2 : ℕ) | (processFiltration X) n] -
            μ[A (n + 1) - A n | (processFiltration X) n] := by
              exact condExp_sub hSqDiffInt hAdiffInt ((processFiltration X) n)
      _ =ᵐ[μ]
          μ[fun ω ↦ (M (n + 1) ω - M n ω) ^ (2 : ℕ) | (processFiltration X) n] -
            μ[A (n + 1) - A n | (processFiltration X) n] := by
              exact (condExp_sqMomentDiff_eq_condExp_sqIncrement hMmart hMsq n).sub
                Filter.EventuallyEq.rfl
      _ =ᵐ[μ] density n - μ[A (n + 1) - A n | (processFiltration X) n] := by
            exact (hSqIncrementCond n).sub Filter.EventuallyEq.rfl
      _ =ᵐ[μ] density n - density n := by
            rw [hAdiff]
            refine Filter.EventuallyEq.rfl.sub ?_
            exact Filter.EventuallyEq.of_eq
              (MeasureTheory.condExp_of_stronglyMeasurable
                ((processFiltration X).le n) (hDensityStrong n) (hDensityInt n))
      _ =ᵐ[μ] 0 := by
            simp
  refine ⟨?_, ?_⟩
  · simpa [M, μ] using hMmart
  · refine ⟨?_, hAPredictable, ?_⟩
    · ext ω
      simp [partialSum_apply]
    · simpa [M, A, μ] using
        MeasureTheory.martingale_of_condExp_sub_eq_zero_nat hMadiff
          (fun n ↦ (hMsq n).sub (hAint n)) hCondZeroSq

/-- A nonnegative density whose partial sums give the compensated chain's square variation
under every deterministic start law agrees pointwise with the matrix row density. -/
theorem squareVariationDensity_unique
    (hp : IsStochasticMatrix p) (h_support : HasAtMostThreePointStepSupport p)
    (h_start : ∀ x : E, (P x : Measure Ω).map (X 0) = Measure.dirac x)
    {f : E → NNReal}
    (h_squareVariation :
      ∀ x : E,
        IsSquareVariationProcess (processFiltration X) (P x : Measure Ω)
          (compensatedTransitionProcess p X)
          (partialSum (fun n ↦ (fun x ↦ (f x : ℝ)) ∘ X n))) :
    (fun x ↦ (f x : ℝ)) = transitionSquareVariationIncrement p := by
  funext x
  let μ : Measure Ω := (P x : Measure Ω)
  let canonicalSquareVariation : ℕ → Ω → ℝ :=
    partialSum (fun n ↦ transitionSquareVariationIncrement p ∘ X n)
  let candidateSquareVariation : ℕ → Ω → ℝ :=
    partialSum (fun n ↦ (fun y ↦ (f y : ℝ)) ∘ X n)
  let difference : ℕ → Ω → ℝ :=
    fun n ω ↦ candidateSquareVariation n ω - canonicalSquareVariation n ω
  have hCanonical :
      IsSquareVariationProcess (processFiltration X) μ (compensatedTransitionProcess p X) canonicalSquareVariation :=
    (compensatedTransitionProcess_martingale_and_squareVariation
      hp h_support x (h_start x)).2
  have hCandidate :
      IsSquareVariationProcess (processFiltration X) μ (compensatedTransitionProcess p X) candidateSquareVariation :=
    h_squareVariation x
  have hDifferenceMartingale : Martingale difference (processFiltration X) μ := by
    -- Proof comment: subtract the two compensated-square martingales; the square terms cancel,
    -- leaving the difference of the two predictable quadratic-variation candidates.
    convert hCanonical.martingale_sq_sub.sub hCandidate.martingale_sq_sub using 1
    funext n ω
    dsimp [difference]
    ring
  have hDifferencePredictable : IsStronglyPredictable (processFiltration X) difference := by
    -- Proof comment: both square-variation witnesses are predictable, so their difference is
    -- predictable as well.
    refine IsStronglyPredictable.of_measurable_add_one
      (hCandidate.predictable.stronglyAdapted 0 |>.sub (hCanonical.predictable.stronglyAdapted 0))
      (fun n ↦ (hCandidate.predictable.measurable_add_one n).sub
        (hCanonical.predictable.measurable_add_one n))
  have hDifferenceTimeOne :
      difference 1 =ᵐ[μ] 0 := by
    -- Proof comment: a predictable martingale is almost surely constant, and here the initial
    -- value is `0` because both partial sums start at `0`.
    calc
      difference 1 =ᵐ[μ] difference 0 :=
        Martingale.eq_zero_of_predictable' hDifferenceMartingale hDifferencePredictable 1
      _ =ᵐ[μ] 0 := by
        filter_upwards [] with ω
        simp [difference, candidateSquareVariation, canonicalSquareVariation, partialSum]
  have hStateTimeOne :
      ∀ᵐ ω ∂ μ,
        (f (X 0 ω) : ℝ) - transitionSquareVariationIncrement p (X 0 ω) = 0 := by
    -- Proof comment: evaluate the partial sums at time `1`; only the time-`0` density remains.
    filter_upwards [hDifferenceTimeOne] with ω hω
    simpa [difference, candidateSquareVariation, canonicalSquareVariation, partialSum] using hω
  have hEqSet :
      MeasurableSet {y : E | (f y : ℝ) - transitionSquareVariationIncrement p y = 0} := by
    have hMeas :
        Measurable (fun y : E ↦ (f y : ℝ) - transitionSquareVariationIncrement p y) :=
      Measurable.of_discrete
    show MeasurableSet ((fun y : E ↦ (f y : ℝ) - transitionSquareVariationIncrement p y) ⁻¹'
      ({0} : Set ℝ))
    simpa using hMeas (measurableSet_singleton (0 : ℝ))
  have hRealization :
      IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X :=
    inferInstance
  have hDiracTimeOne :
      ∀ᵐ y ∂ Measure.dirac x,
        (f y : ℝ) - transitionSquareVariationIncrement p y = 0 := by
    -- Proof comment: push the almost-sure time-`1` identity through the deterministic start law
    -- `X 0 ∼ δ_x`.
    rw [← h_start x]
    exact
      (MeasureTheory.ae_map_iff
        (hRealization.measurable_process 0).aemeasurable
        hEqSet).2 hStateTimeOne
  have hx :
      (f x : ℝ) - transitionSquareVariationIncrement p x = 0 := by
    simpa using hDiracTimeOne
  exact sub_eq_zero.mp hx

end

end ProbabilityTheory

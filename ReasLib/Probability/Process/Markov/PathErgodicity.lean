/-
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Xuanzhi Ren
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Probability.Process.Markov.StationaryPath
public import ReasLib.Probability.Process.Markov.InvariantRecurrence
public import ReasLib.Probability.Process.Markov.Ergodicity
public import ReasLib.Dynamics.Ergodic.StrongMixing
public import Mathlib.Dynamics.Ergodic.Ergodic
import ReasLib.Data.Stream.Iterate
import ReasLib.Probability.Process.Markov.Harmonic
import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ergodicity and mixing of stationary Markov paths

An irreducible countable-state Markov chain with an invariant probability
measure has an ergodic one-sided shift under its stationary path law.
The proof studies the harmonic function assigning to each starting
state the probability of a shift-invariant event. The shift is strongly
mixing exactly when the transition kernel is aperiodic. In the aperiodic
case, a successful coupling gives convergence of shifted path-event
probabilities from each start to their stationary values.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 20.
-/

public section

open MeasureTheory Filter
open scoped ENNReal ProbabilityTheory Topology symmDiff

noncomputable section

universe u v

namespace ProbabilityTheory

variable {E : Type u} [MeasurableSpace E] [DiscreteMeasurableSpace E] [Countable E]
variable {Ω : Type v} [MeasurableSpace Ω]

variable {p : E → E → ℝ≥0∞} {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
variable [IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X]

/-- A shift-invariant path event induces a harmonic state observable via
the realized path-law kernel. -/
private lemma shiftInvariantEvent_pathKernel_isHarmonic
    {A : Set (ℕ → E)} (hA : MeasurableSet A) (hshiftA : Stream'.tail ⁻¹' A = A) :
    IsHarmonic (discreteMatrixKernel p)
      (fun x : E ↦ (realizationPathKernel (p := p) P X x).real A) := by
  have : IsMarkovKernel (discreteMatrixKernel p) := by
    simpa only [pow_one] using (inferInstance : IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X).semigroup.isMarkovKernel 1
  let f : E → ℝ := fun x : E ↦ (realizationPathKernel (p := p) P X x).real A
  have hf_bound : ∀ x : E, ‖f x‖ ≤ 1 := by
    intro x
    have hnonneg : 0 ≤ f x := MeasureTheory.measureReal_nonneg
    have hle : f x ≤ 1 := by
      simpa [f] using
        (MeasureTheory.measureReal_le_one
          (μ := realizationPathKernel (p := p) P X x) (s := A))
    simpa [Real.norm_of_nonneg hnonneg] using hle
  have hf_int : ∀ x : E, Integrable f ((discreteMatrixKernel p) x) := by
    intro x
    -- Proof comment: the path-event row mass is bounded by `1`, so it is integrable against each
    -- one-step row of the transition kernel.
    refine Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1 ?_
    exact Filter.Eventually.of_forall fun y ↦ hf_bound y
  have htail_one : (Stream'.tail^[1]) ⁻¹' A = A := by
    simpa using hshiftA
  have hmean : ∀ x : E, f x = ∫ y, f y ∂((discreteMatrixKernel p) x) := by
    intro x
    have hleft :
        (realizationPathKernel (p := p) P X x).real ((Stream'.tail^[1]) ⁻¹' A) = f x := by
      exact congrArg ((realizationPathKernel (p := p) P X x).real) htail_one
    -- Proof comment: one-step shift invariance turns the tail-preimage mass back into the
    -- original event mass, and the iterate-tail kernel identity then gives the harmonic average.
    calc
      f x = (realizationPathKernel (p := p) P X x).real ((Stream'.tail^[1]) ⁻¹' A) := hleft.symm
      _ = ∫ y, (realizationPathKernel (p := p) P X y).real A
            ∂((discreteMatrixKernel p ^ 1) x) := by
              exact realizationPathKernel_iterateTail_real_eq_kernelAverage
                (p := p) (P := P) (X := X) hA x 1
      _ = ∫ y, f y ∂((discreteMatrixKernel p) x) := by
            simpa [f]
  exact ⟨hf_int, hmean⟩

/-- The stationary path-law correlation of the zero-coordinate singleton
event `{ω | ω 0 = x}` with its `n`-step shift is exactly the invariant singleton mass times the
`n`-step self-return mass at `x`. -/
private lemma zeroCoordinateSingletonCorrelation_eq_invariantMass_mul_stepMass
    {π : ProbabilityMeasure E} (x : E) (n : ℕ) :
    let Ax : Set (ℕ → E) := {ω | ω 0 = x}
    (stationaryProcessPathLaw (p := p) P X π : Measure (ℕ → E))
      (Ax ∩ (Stream'.tail^[n]) ⁻¹' Ax) =
        π {x} * ((discreteMatrixKernel p ^ n) x) ({x} : Set E) := by
  classical
  let hReal : IsMarkovProcessRealization (fun m : ℕ ↦ discreteMatrixKernel p ^ m) P X :=
    inferInstance
  let Ax : Set (ℕ → E) := {ω | ω 0 = x}
  let AΩ : Set Ω := X 0 ⁻¹' ({x} : Set E)
  let BΩ : Set Ω := X n ⁻¹' ({x} : Set E)
  have hX0_meas : Measurable (X 0) := hReal.measurable_process 0
  have hXn_meas : Measurable (X n) := hReal.measurable_process n
  have hAΩ_meas : MeasurableSet AΩ := hX0_meas (measurableSet_singleton x)
  have hBΩ_meas : MeasurableSet BΩ := hXn_meas (measurableSet_singleton x)
  have hAx_meas : MeasurableSet Ax := by
    -- Proof comment: the zero-coordinate singleton event is the preimage of `{x}` under `eval 0`.
    change MeasurableSet ((Function.eval 0 : (ℕ → E) → E) ⁻¹' ({x} : Set E))
    exact (measurable_pi_apply 0 : Measurable (Function.eval 0 : (ℕ → E) → E))
      (measurableSet_singleton x)
  have hAx_preimage :
      (fun ω : Ω ↦ fun k : ℕ ↦ X k ω) ⁻¹' (Ax ∩ (Stream'.tail^[n]) ⁻¹' Ax) = AΩ ∩ BΩ := by
    -- Proof comment: on the pushed-forward trajectory, membership in the shifted singleton event
    -- is exactly the state event `X n = x`.
    ext ω
    constructor
    · rintro ⟨h0, hn⟩
      refine ⟨?_, ?_⟩
      · simpa [Ax, AΩ] using! h0
      · change (Stream'.tail^[n]) (fun k : ℕ ↦ X k ω) 0 = x at hn
        simpa [BΩ, Function.eval] using
          (show X n ω = x by
            simpa [Function.eval] using
              (Stream'.iterate_tail_apply (fun k : ℕ ↦ X k ω) n 0).symm.trans hn)
    · rintro ⟨h0, hn⟩
      refine ⟨?_, ?_⟩
      · simpa [Ax, AΩ] using! h0
      · change (Stream'.tail^[n]) (fun k : ℕ ↦ X k ω) 0 = x
        simpa [Function.eval] using
          (Stream'.iterate_tail_apply (fun k : ℕ ↦ X k ω) n 0).trans hn
  have hPx0 :
      (P x : Measure Ω) AΩ = 1 := by
    have hInit :=
      congrArg (fun μ : Measure E ↦ μ ({x} : Set E)) (hReal.initial_eq x)
    simpa [AΩ, Measure.map_apply hX0_meas (measurableSet_singleton x)] using hInit
  have hPxc : (P x : Measure Ω) AΩᶜ = 0 := by
    -- Proof comment: under `P x`, the initial state is almost surely `x`, so the complement of
    -- `{X 0 = x}` is null.
    simpa [hPx0] using measure_compl (μ := (P x : Measure Ω)) hAΩ_meas
  have hterm :
      ∀ y : E,
        (P y : Measure Ω) (AΩ ∩ BΩ) =
          if y = x then ((discreteMatrixKernel p ^ n) x) ({x} : Set E) else 0 := by
    intro y
    by_cases hy : y = x
    · subst y
      have hdiff_zero : (P x : Measure Ω) (BΩ \ AΩ) = 0 :=
        measure_mono_null (fun ω hω ↦ hω.2) hPxc
      have hinter :
          (P x : Measure Ω) (AΩ ∩ BΩ) = (P x : Measure Ω) BΩ := by
        -- Proof comment: the null exceptional set `AΩᶜ` removes the `X 0 = x` constraint under
        -- the start law `P x`.
        have hsplit := MeasureTheory.measure_inter_add_sdiff (μ := (P x : Measure Ω)) BΩ hAΩ_meas
        have hsplit' : (P x : Measure Ω) (AΩ ∩ BΩ) + (P x : Measure Ω) (BΩ \ AΩ) =
            (P x : Measure Ω) BΩ := by
          simpa [Set.inter_comm] using hsplit
        rw [hdiff_zero, add_zero] at hsplit'
        exact hsplit'
      have htrans :=
        congrArg (fun μ : Measure E ↦ μ ({x} : Set E)) (hReal.transition_eq x n)
      have hBΩ_eq :
          (P x : Measure Ω) BΩ = ((discreteMatrixKernel p ^ n) x) ({x} : Set E) := by
        simpa [BΩ, Measure.map_apply hXn_meas (measurableSet_singleton x)] using htrans
      simpa using hinter.trans hBΩ_eq
    · have hAy :
          (P y : Measure Ω) AΩ = 0 := by
        have hInit :=
          congrArg (fun μ : Measure E ↦ μ ({x} : Set E)) (hReal.initial_eq y)
        simpa [AΩ, hy, Measure.map_apply hX0_meas (measurableSet_singleton x)] using hInit
      have hinter_zero : (P y : Measure Ω) (AΩ ∩ BΩ) = 0 :=
        measure_mono_null Set.inter_subset_left hAy
      simpa [hy] using hinter_zero
  -- Proof comment: expand the stationary law as the weighted sum over start states and collapse
  -- the sum to the single start state `x`.
  calc
    (stationaryProcessPathLaw (p := p) P X π : Measure (ℕ → E))
        (Ax ∩ (Stream'.tail^[n]) ⁻¹' Ax)
        =
          stationaryLaw P π (AΩ ∩ BΩ) := by
            have hmap :
                (Measure.map (fun ω : Ω ↦ fun k : ℕ ↦ X k ω) (stationaryLaw P π))
                    (Ax ∩ (Stream'.tail^[n]) ⁻¹' Ax) =
                  stationaryLaw P π
                    ((fun ω : Ω ↦ fun k : ℕ ↦ X k ω) ⁻¹'
                      (Ax ∩ (Stream'.tail^[n]) ⁻¹' Ax)) := by
              exact Measure.map_apply (measurable_pi_iff.2 (inferInstance : IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X).measurable_process)
                (hAx_meas.inter ((Stream'.measurable_tail (α := E)).iterate n hAx_meas))
            simpa [stationaryProcessPathLaw_def (p := p) P X π, hAx_preimage] using! hmap
    _ =
        ∑' y : E, (((π : Measure E) ({y} : Set E)) • (P y : Measure Ω)) (AΩ ∩ BΩ) := by
          rw [stationaryLaw_eq_sum, Measure.sum_apply _ (hAΩ_meas.inter hBΩ_meas)]
    _ =
        ∑' y : E,
          ((π : Measure E) ({y} : Set E)) *
            (if y = x then ((discreteMatrixKernel p ^ n) x) ({x} : Set E) else 0) := by
          refine tsum_congr fun y ↦ ?_
          rw [Measure.smul_apply]
          simp [hterm y]
    _ = π {x} * ((discreteMatrixKernel p ^ n) x) ({x} : Set E) := by
          rw [tsum_eq_single x]
          · simp
          · intro y hy
            simp [hy]

/-- Under the stationary law of an invariant distribution, every bounded
harmonic square moment agrees with the invariant square moment. -/
private lemma stationaryLaw_harmonic_square_eq_invariant
    {π : ProbabilityMeasure E}
    (hπ : Kernel.Invariant (discreteMatrixKernel p) (π : Measure E))
    {f : E → ℝ} (hf_bdd : Bornology.IsBounded (Set.range f)) (n : ℕ) :
    ∫ ω, (f (X n ω)) ^ 2 ∂stationaryLaw P π = ∫ z, (f z) ^ 2 ∂(π : Measure E) := by
  let μ : Measure Ω := stationaryLaw P π
  let hReal : IsMarkovProcessRealization (fun m : ℕ ↦ discreteMatrixKernel p ^ m) P X :=
    inferInstance
  obtain ⟨R, hR⟩ := Bornology.IsBounded.exists_norm_le (s := Set.range f) hf_bdd
  have hf_bound : ∀ z : E, ‖f z‖ ≤ R := fun z ↦ hR _ ⟨z, rfl⟩
  have hf_sq_int_pi : Integrable (fun z : E ↦ (f z) ^ 2) (π : Measure E) := by
    -- Proof comment: boundedness of `f` gives integrability of its square under the invariant
    -- distribution.
    refine Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable (R ^ 2) ?_
    exact Filter.Eventually.of_forall fun z ↦ by
      have hz := hf_bound z
      have hR_nonneg : 0 ≤ R := le_trans (norm_nonneg (f z)) hz
      simpa [pow_two, abs_mul] using
        mul_le_mul hz hz (norm_nonneg _) hR_nonneg
  -- Proof comment: rewrite the time-`n` square moment through the marginal law of `X n` and
  -- then use stationarity of that marginal.
  calc
    ∫ ω, (f (X n ω)) ^ 2 ∂μ
        = ∫ z, (f z) ^ 2 ∂(Measure.map (X n) μ) := by
            symm
            exact
              integral_map (hReal.measurable_process n).aemeasurable
                Measurable.of_discrete.aestronglyMeasurable
    _ = ∫ z, (f z) ^ 2 ∂(π : Measure E) := by
          rw [stationaryLaw_map_process_eq_invariant (P := P) (X := X) (p := p) hπ n]

/-- Under the stationary law, the harmonic cross moment at times `0`
and `n` equals the invariant square moment. -/
private lemma stationaryLaw_harmonic_cross_eq_invariant
    {π : ProbabilityMeasure E}
    {f : E → ℝ} (hf_bdd : Bornology.IsBounded (Set.range f))
    (hf_harmonic : IsHarmonic (discreteMatrixKernel p) f) (n : ℕ) :
    ∫ ω, f (X 0 ω) * f (X n ω) ∂stationaryLaw P π = ∫ z, (f z) ^ 2 ∂(π : Measure E) := by
  let μ : Measure Ω := stationaryLaw P π
  let hReal : IsMarkovProcessRealization (fun m : ℕ ↦ discreteMatrixKernel p ^ m) P X :=
    inferInstance
  obtain ⟨R, hR⟩ := Bornology.IsBounded.exists_norm_le (s := Set.range f) hf_bdd
  have hf_bound : ∀ z : E, ‖f z‖ ≤ R := fun z ↦ hR _ ⟨z, rfl⟩
  have hf_sq_int_pi : Integrable (fun z : E ↦ (f z) ^ 2) (π : Measure E) := by
    -- Proof comment: the same boundedness estimate controls the square moment on the state
    -- space.
    refine Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable (R ^ 2) ?_
    exact Filter.Eventually.of_forall fun z ↦ by
      have hz := hf_bound z
      have hR_nonneg : 0 ≤ R := le_trans (norm_nonneg (f z)) hz
      simpa [pow_two, abs_mul] using
        mul_le_mul hz hz (norm_nonneg _) hR_nonneg
  let hprod : Ω → ℝ := fun ω ↦ f (X 0 ω) * f (X n ω)
  have hprod_int : Integrable hprod μ := by
    -- Proof comment: boundedness of `f` also controls the product moment under the stationary
    -- mixture law.
    refine Integrable.of_bound
      (((Measurable.of_discrete.comp (hReal.measurable_process 0)).mul
        (Measurable.of_discrete.comp (hReal.measurable_process n))).aestronglyMeasurable)
      (R * R) ?_
    exact Filter.Eventually.of_forall fun ω ↦ by
      have hR_nonneg : 0 ≤ R := le_trans (norm_nonneg (f (X 0 ω))) (hf_bound _)
      calc
        ‖hprod ω‖ = ‖f (X 0 ω)‖ * ‖f (X n ω)‖ := by
          simpa [hprod] using abs_mul (f (X 0 ω)) (f (X n ω))
        _ ≤ R * R := by
          exact mul_le_mul (hf_bound _) (hf_bound _) (norm_nonneg _) hR_nonneg
  have hprod_sum :
      Integrable hprod
        (Measure.sum fun x ↦ ((π : Measure E) ({x} : Set E)) • (P x : Measure Ω)) := by
    simpa [μ, stationaryLaw_eq_sum (P := P) (π := π)] using hprod_int
  -- Proof comment: expand the stationary mixture state-by-state and use the harmonic
  -- expectation identity on each start state.
  calc
    ∫ ω, hprod ω ∂μ
        = ∫ ω, hprod ω ∂(Measure.sum fun x ↦
            ((π : Measure E) ({x} : Set E)) • (P x : Measure Ω)) := by
              rw [show μ = stationaryLaw P π by rfl, stationaryLaw_eq_sum (P := P) (π := π)]
    _ = ∑' x : E, ∫ ω, hprod ω ∂((((π : Measure E) ({x} : Set E)) • (P x : Measure Ω))) := by
          simpa using
            (MeasureTheory.integral_sum_measure
              (μ := fun x ↦ ((π : Measure E) ({x} : Set E)) • (P x : Measure Ω))
              (f := hprod) hprod_sum)
    _ = ∑' x : E, ((π : Measure E) ({x} : Set E)).toReal * ∫ ω, hprod ω ∂(P x : Measure Ω) := by
          refine tsum_congr fun x ↦ ?_
          simpa [smul_eq_mul] using
            (MeasureTheory.integral_smul_measure (μ := (P x : Measure Ω)) (f := hprod)
              ((π : Measure E) ({x} : Set E)))
    _ = ∑' x : E, ((π : Measure E) ({x} : Set E)).toReal * (f x) ^ 2 := by
          refine tsum_congr fun x ↦ ?_
          have hstart_mem :
              X 0 ⁻¹' ({x} : Set E) ∈ ae (P x : Measure Ω) := by
            exact
              (mem_ae_iff_prob_eq_one
                ((hReal.measurable_process 0) (measurableSet_singleton x))).2
                (hReal.initial_singleton x)
          calc
            ((π : Measure E) ({x} : Set E)).toReal * ∫ ω, hprod ω ∂(P x : Measure Ω)
                = ((π : Measure E) ({x} : Set E)).toReal *
                    ∫ ω, f x * f (X n ω) ∂(P x : Measure Ω) := by
                      congr 1
                      refine integral_congr_ae ?_
                      filter_upwards [hstart_mem] with ω hω
                      have h0 : X 0 ω = x := by simpa using hω
                      simp [hprod, h0]
            _ = ((π : Measure E) ({x} : Set E)).toReal *
                  (f x * ∫ ω, f (X n ω) ∂(P x : Measure Ω)) := by
                    rw [integral_const_mul]
            _ = ((π : Measure E) ({x} : Set E)).toReal * (f x * f x) := by
                  rw [harmonicExpectation_eq_start_of_realization
                    (p := p) (P := P) (X := X) (f := f) hf_bdd hf_harmonic x n]
            _ = ((π : Measure E) ({x} : Set E)).toReal * (f x) ^ 2 := by ring
    _ = ∫ z, (f z) ^ 2 ∂(π : Measure E) := by
          symm
          simpa [hprod, smul_eq_mul] using!
            (MeasureTheory.integral_countable (μ := (π : Measure E))
              (f := fun z : E ↦ (f z) ^ 2) hf_sq_int_pi)

/-- Under the stationary law of an invariant distribution, every bounded
harmonic observable takes the same value at times `0` and `n` almost surely. -/
private lemma stationaryLaw_harmonic_process_ae_eq_initial
    {π : ProbabilityMeasure E}
    (hπ : Kernel.Invariant (discreteMatrixKernel p) (π : Measure E))
    {f : E → ℝ} (hf_bdd : Bornology.IsBounded (Set.range f))
    (hf_harmonic : IsHarmonic (discreteMatrixKernel p) f) (n : ℕ) :
    (fun ω ↦ f (X n ω)) =ᵐ[stationaryLaw P π] fun ω ↦ f (X 0 ω) := by
  let μ : Measure Ω := stationaryLaw P π
  let hReal : IsMarkovProcessRealization (fun m : ℕ ↦ discreteMatrixKernel p ^ m) P X :=
    inferInstance
  obtain ⟨R, hR⟩ := Bornology.IsBounded.exists_norm_le (s := Set.range f) hf_bdd
  have hf_bound : ∀ z : E, ‖f z‖ ≤ R := fun z ↦ hR _ ⟨z, rfl⟩
  have htime_sq_int : ∀ m : ℕ, Integrable (fun ω ↦ (f (X m ω)) ^ 2) μ := by
    intro m
    -- Proof comment: boundedness of `f` controls every square along the realization.
    refine Integrable.of_bound
      ((Measurable.of_discrete.comp (hReal.measurable_process m)).pow_const 2).aestronglyMeasurable
      (R ^ 2) ?_
    exact Filter.Eventually.of_forall fun ω ↦ by
      have hz := hf_bound (X m ω)
      have hR_nonneg : 0 ≤ R := le_trans (norm_nonneg (f (X m ω))) hz
      simpa [pow_two, abs_mul] using
        mul_le_mul hz hz (norm_nonneg _) hR_nonneg
  let hprod : Ω → ℝ := fun ω ↦ f (X 0 ω) * f (X n ω)
  have hprod_int : Integrable hprod μ := by
    -- Proof comment: the product term is bounded by the product of the uniform bounds.
    refine Integrable.of_bound
      (((Measurable.of_discrete.comp (hReal.measurable_process 0)).mul
        (Measurable.of_discrete.comp (hReal.measurable_process n))).aestronglyMeasurable)
      (R * R) ?_
    exact Filter.Eventually.of_forall fun ω ↦ by
      have hR_nonneg : 0 ≤ R := le_trans (norm_nonneg (f (X 0 ω))) (hf_bound _)
      calc
        ‖hprod ω‖ = ‖f (X 0 ω)‖ * ‖f (X n ω)‖ := by
          simpa [hprod] using abs_mul (f (X 0 ω)) (f (X n ω))
        _ ≤ R * R := by
          exact mul_le_mul (hf_bound _) (hf_bound _) (norm_nonneg _) hR_nonneg
  let hdiffSq : Ω → ℝ := fun ω ↦ (f (X n ω) - f (X 0 ω)) ^ 2
  have hdiffSq_int : Integrable hdiffSq μ := by
    -- Proof comment: the squared difference is bounded by the square of the doubled uniform
    -- bound.
    have hdiffSq_measurable : Measurable hdiffSq := by
      exact
        (((Measurable.of_discrete.comp (hReal.measurable_process n)).sub
          (Measurable.of_discrete.comp (hReal.measurable_process 0))).pow_const 2)
    have hdiffSq_meas : AEStronglyMeasurable hdiffSq μ := by
      exact hdiffSq_measurable.aestronglyMeasurable
    refine Integrable.of_bound
      hdiffSq_meas
      ((2 * R) ^ 2) ?_
    exact Filter.Eventually.of_forall fun ω ↦ by
      have hω :
          ‖f (X n ω) - f (X 0 ω)‖ ≤ 2 * R := by
        calc
          ‖f (X n ω) - f (X 0 ω)‖ ≤ ‖f (X n ω)‖ + ‖f (X 0 ω)‖ := by
            simpa [sub_eq_add_neg] using norm_add_le (f (X n ω)) (-f (X 0 ω))
          _ ≤ R + R := add_le_add (hf_bound _) (hf_bound _)
          _ = 2 * R := by ring
      have hR_nonneg : 0 ≤ 2 * R := by
        nlinarith [norm_nonneg (f (X n ω) - f (X 0 ω)), hω]
      have hωsq :
          ‖f (X n ω) - f (X 0 ω)‖ * ‖f (X n ω) - f (X 0 ω)‖ ≤ (2 * R) * (2 * R) :=
        mul_le_mul hω hω (norm_nonneg _) hR_nonneg
      simpa [hdiffSq, pow_two, abs_mul] using hωsq
  have hdiffSq_nonneg :
      0 ≤ᵐ[μ] hdiffSq := Filter.Eventually.of_forall fun ω ↦ sq_nonneg _
  have hsum_sq_int :
      Integrable (fun ω ↦ (f (X n ω)) ^ 2 + (f (X 0 ω)) ^ 2) μ :=
    (htime_sq_int n).add (htime_sq_int 0)
  have hdiffSq_zero : ∫ ω, hdiffSq ω ∂μ = 0 := by
    -- Proof comment: expand the square and substitute the already isolated square and cross
    -- identities.
    calc
      ∫ ω, hdiffSq ω ∂μ
          = ∫ ω, ((f (X n ω)) ^ 2 + (f (X 0 ω)) ^ 2 - 2 * (f (X 0 ω) * f (X n ω))) ∂μ := by
              refine integral_congr_ae <| Filter.Eventually.of_forall fun ω ↦ ?_
              ring
      _ = (∫ ω, (f (X n ω)) ^ 2 ∂μ + ∫ ω, (f (X 0 ω)) ^ 2 ∂μ) -
            ∫ ω, 2 * hprod ω ∂μ := by
              rw [integral_sub hsum_sq_int (hprod_int.const_mul 2)]
              rw [integral_add (htime_sq_int n) (htime_sq_int 0)]
      _ = (∫ z, (f z) ^ 2 ∂(π : Measure E) + ∫ z, (f z) ^ 2 ∂(π : Measure E)) -
            2 * ∫ ω, hprod ω ∂μ := by
              have hsqn :
                  ∫ ω, (f (X n ω)) ^ 2 ∂μ = ∫ z, (f z) ^ 2 ∂(π : Measure E) :=
                stationaryLaw_harmonic_square_eq_invariant
                  (P := P) (X := X) (p := p) hπ hf_bdd n
              have hsq0 :
                  ∫ ω, (f (X 0 ω)) ^ 2 ∂μ = ∫ z, (f z) ^ 2 ∂(π : Measure E) :=
                stationaryLaw_harmonic_square_eq_invariant
                  (P := P) (X := X) (p := p) hπ hf_bdd 0
              rw [integral_const_mul, hsqn, hsq0]
      _ = 0 := by
            rw [stationaryLaw_harmonic_cross_eq_invariant
              (P := P) (X := X) (p := p) (π := π) hf_bdd hf_harmonic n]
            ring_nf
  have hsq_ae :
      hdiffSq =ᵐ[μ] 0 := by
    exact
      (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae hdiffSq_nonneg hdiffSq_int).1
        hdiffSq_zero
  filter_upwards [hsq_ae] with ω hω
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hω)

/-- Irreducibility forces the path-kernel mass of a shift-invariant
event to be constant in the starting state. -/
private lemma shiftInvariantEvent_pathKernel_mass_constant
    (hirr : IsIrreducibleMarkovChain P X)
    {π : ProbabilityMeasure E}
    (hπ : Kernel.Invariant (discreteMatrixKernel p) (π : Measure E))
    {A : Set (ℕ → E)} (hA : MeasurableSet A) (hshiftA : Stream'.tail ⁻¹' A = A) :
    ∀ x y : E,
      (realizationPathKernel (p := p) P X x).real A =
        (realizationPathKernel (p := p) P X y).real A := by
  let f : E → ℝ := fun z : E ↦ (realizationPathKernel (p := p) P X z).real A
  have hf_harmonic :
      IsHarmonic (discreteMatrixKernel p) f :=
    shiftInvariantEvent_pathKernel_isHarmonic
      (P := P) (X := X) (p := p) hA hshiftA
  have hf_bdd : Bornology.IsBounded (Set.range f) := by
    have hIcc : Bornology.IsBounded (Set.Icc (0 : ℝ) 1) := Metric.isBounded_Icc 0 1
    refine hIcc.subset ?_
    rintro _ ⟨z, rfl⟩
    constructor
    · exact MeasureTheory.measureReal_nonneg
    · simpa [f] using
        (MeasureTheory.measureReal_le_one
          (μ := realizationPathKernel (p := p) P X z) (s := A))
  intro x y
  obtain ⟨n, hxy_pos⟩ :
      ∃ n : ℕ, 0 < ((discreteMatrixKernel p ^ n) x) ({y} : Set E) := by
    have hIrr := hirr.isCountIrreducible (κ := discreteMatrixKernel p)
    simpa using hIrr.irreducible (A := ({y} : Set E)) (MeasurableSet.singleton y) (by simp) x
  have hEqAE :
      (fun ω ↦ f (X n ω)) =ᵐ[stationaryLaw P π] fun ω ↦ f (X 0 ω) :=
    stationaryLaw_harmonic_process_ae_eq_initial
      (P := P) (X := X) (p := p) hπ hf_bdd hf_harmonic n
  let S : Set Ω := X 0 ⁻¹' ({x} : Set E) ∩ X n ⁻¹' ({y} : Set E)
  have hS_pos : 0 < stationaryLaw P π S := by
    -- Proof comment: irreducibility gives a positive `x → y` transition at some time, and the
    -- stationary singleton mass at `x` is strictly positive as well.
    have hπx_pos : 0 < π {x} :=
      invariantDistribution_apply_singleton_pos (P := P) (X := X) (p := p) hirr hπ x
    have hπx_pos' : 0 < ((π : Measure E) ({x} : Set E)) := by
      simpa [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] using
        (show 0 < ((π {x} : NNReal) : ℝ≥0∞) from by
          exact_mod_cast hπx_pos)
    rw [stationaryLaw_zeroTime_nTime_singleton_eq (P := P) (X := X) (p := p) (π := π) x y n]
    positivity
  by_contra hneq
  have hbad_zero :
      stationaryLaw P π {ω : Ω | f (X n ω) ≠ f (X 0 ω)} = 0 := by
    -- Proof comment: almost-everywhere equality is exactly the nullity of the disagreement set.
    simpa [Filter.EventuallyEq, ae_iff] using hEqAE
  have hsubset :
      S ⊆ {ω : Ω | f (X n ω) ≠ f (X 0 ω)} := by
    intro ω hω
    rcases hω with ⟨hx, hy⟩
    have hx0 : X 0 ω = x := by simpa using hx
    have hyn : X n ω = y := by simpa using hy
    have hneq' : f y ≠ f x := fun h => hneq h.symm
    simpa [S, f, hx0, hyn] using hneq'
  have hS_zero : stationaryLaw P π S = 0 :=
    measure_mono_null hsubset hbad_zero
  exact hS_pos.ne' hS_zero

/-- A measurable shift-invariant event has the same path-kernel row mass
for every start state, hence equal to its stationary path-law mass. -/
private lemma shiftInvariantEvent_pathKernel_value_eq_stationaryMass
    (hirr : IsIrreducibleMarkovChain P X)
    {π : ProbabilityMeasure E}
    (hπ : Kernel.Invariant (discreteMatrixKernel p) (π : Measure E))
    {A : Set (ℕ → E)} (hA : MeasurableSet A) (hshiftA : Stream'.tail ⁻¹' A = A) :
    ∀ x : E,
      (realizationPathKernel (p := p) P X x).real A =
        (stationaryProcessPathLaw (p := p) P X π : Measure (ℕ → E)).real A := by
  let Q : Measure (ℕ → E) := stationaryProcessPathLaw (p := p) P X π
  intro x
  have hconst :
      ∀ y : E,
        (realizationPathKernel (p := p) P X y).real A =
          (realizationPathKernel (p := p) P X x).real A := by
    intro y
    exact
      (shiftInvariantEvent_pathKernel_mass_constant
        (P := P) (X := X) (p := p) hirr hπ hA hshiftA y x)
  have hQ :
      Q.real A = ∫ y, (realizationPathKernel (p := p) P X y).real A ∂(π : Measure E) := by
    exact stationaryProcessPathLaw_real_eq_integral
      (P := P) (X := X) (p := p) (π := π) hA
  -- Proof comment: the harmonic argument already showed that every row mass agrees with the row
  -- started from `x`, so integrating against `π` leaves that common value unchanged.
  calc
    (realizationPathKernel (p := p) P X x).real A
        = ∫ y, (realizationPathKernel (p := p) P X x).real A ∂(π : Measure E) := by
            simp
    _ = ∫ y, (realizationPathKernel (p := p) P X y).real A ∂(π : Measure E) := by
          refine integral_congr_ae <| Filter.Eventually.of_forall fun y ↦ ?_
          exact (hconst y).symm
    _ = Q.real A := hQ.symm

/-- Shifting a future path by `n` steps is the same as moving the
starting time of the future path from `N` to `N + n`. -/
private lemma futurePathPreimage_iterateTail_eq
    (N n : ℕ) (B : Set (ℕ → E)) :
    (futurePath X N) ⁻¹' ((Stream'.tail^[n]) ⁻¹' B) =
      (futurePath X (N + n)) ⁻¹' B := by
  -- Proof comment: `Stream'.tail^[n]` deletes the first `n` shifted coordinates, which is the
  -- same as starting the shifted path directly at time `N + n`.
  ext ω
  change ((Stream'.tail^[n]) (futurePath X N ω)) ∈ B ↔
    (fun k : ℕ ↦ X (k + (N + n)) ω) ∈ B
  simpa [futurePath, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using!
    congrArg (fun f : ℕ → E ↦ f ∈ B)
      (funext fun k ↦ Stream'.iterate_tail_apply (futurePath X N ω) n k)

/-- A measurable shift-invariant event is independent of every finite
cylinder under the stationary path law. -/
private lemma shiftInvariantEvent_cylinder_real_eq_product
    (hirr : IsIrreducibleMarkovChain P X)
    {π : ProbabilityMeasure E}
    (hπ : Kernel.Invariant (discreteMatrixKernel p) (π : Measure E))
    {A : Set (ℕ → E)} (hA : MeasurableSet A) (hshiftA : Stream'.tail ⁻¹' A = A)
    {s : Finset ℕ} {A0 : Set (s → E)} (hA0 : MeasurableSet A0) :
    let Q : Measure (ℕ → E) := stationaryProcessPathLaw (p := p) P X π
    let C : Set (ℕ → E) := MeasureTheory.cylinder s A0
    Q.real (C ∩ A) = Q.real C * Q.real A := by
  let Q : Measure (ℕ → E) := stationaryProcessPathLaw (p := p) P X π
  let C : Set (ℕ → E) := MeasureTheory.cylinder s A0
  let traj : Ω → ℕ → E := fun ω : Ω ↦ fun k : ℕ ↦ X k ω
  let N : ℕ := s.sup id
  let AΩ : Set Ω := traj ⁻¹' C
  let hReal : IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X :=
    inferInstance
  have hgenerated_le : generatedFiltrationSpace X N ≤ ‹MeasurableSpace Ω› := by
    rw [generatedFiltrationSpace_eq_processPrefix_comap X N]
    exact (measurable_processPrefix X hReal.measurable_process N).comap_le
  have hC : MeasurableSet C := by
    -- Proof comment: finite cylinders are measurable because they are finite-coordinate
    -- restriction preimages.
    simpa [C, MeasureTheory.cylinder] using! hA0.preimage (Finset.measurable_restrict s)
  have hAΩ :
      MeasurableSet[generatedFiltrationSpace X N] AΩ := by
    -- Proof comment: the cylinder depends only on coordinates up to `N = s.sup id`.
    simpa [AΩ, C, traj, N] using
      cylinderTrajectoryPreimage_measurableInFiltration
        (X := X) (s := s) (A0 := A0) hA0
  have hAΩ_ambient : MeasurableSet AΩ := hgenerated_le AΩ hAΩ
  have hQC :
      Q.real C = (stationaryLaw P π).real AΩ := by
    -- Proof comment: unfold the stationary path law once to rewrite the cylinder mass as a
    -- stationary realization-law mass of the corresponding history event.
    simpa [Q, C, AΩ, traj] using!
      congrArg ENNReal.toReal
        (stationaryProcessPathLaw_apply
          (P := P) (X := X) (p := p) π (A := C) hC)
  have hshiftN : (Stream'.tail^[N]) ⁻¹' A = A := by
    -- Proof comment: a one-step invariant event is automatically invariant under every iterate of
    -- the shift.
    simpa [Set.preimage_iterate_eq] using!
      (Function.IsFixedPt.preimage_iterate (f := Stream'.tail) hshiftA N)
  calc
    Q.real (C ∩ A)
        = (stationaryLaw P π).real (AΩ ∩ (futurePath X N) ⁻¹' A) := by
            have hCA : MeasurableSet (C ∩ A) := hC.inter hA
            calc
              Q.real (C ∩ A)
                  = (stationaryLaw P π).real (traj ⁻¹' (C ∩ A)) := by
                      simpa [Q, traj] using!
                        congrArg ENNReal.toReal
                          (stationaryProcessPathLaw_apply
                            (P := P) (X := X) (p := p) π (A := C ∩ A) hCA)
              _ = (stationaryLaw P π).real (AΩ ∩ (futurePath X N) ⁻¹' A) := by
                    congr 1
                    calc
                      traj ⁻¹' (C ∩ A) = traj ⁻¹' C ∩ traj ⁻¹' A := by
                        rw [Set.preimage_inter]
                      _ = AΩ ∩ traj ⁻¹' A := by
                            rfl
                      _ = AΩ ∩ traj ⁻¹' ((Stream'.tail^[N]) ⁻¹' A) := by
                            exact congrArg (fun s : Set (ℕ → E) ↦ AΩ ∩ traj ⁻¹' s) hshiftN.symm
                      _ = AΩ ∩ (futurePath X N) ⁻¹' A := by
                            have h := futurePathPreimage_iterateTail_eq (X := X) 0 N A
                            rw [Nat.zero_add] at h
                            exact congrArg (fun s : Set Ω ↦ AΩ ∩ s) h
    _ = ∫ ω in AΩ, (realizationPathKernel (p := p) P X (X N ω)).real A ∂stationaryLaw P π := by
          simpa using
            stationaryLaw_history_future_real_eq_integral
              (P := P) (X := X) (p := p) (π := π) (N := N) (AΩ := AΩ) hAΩ hA
    _ = ∫ ω in AΩ, Q.real A ∂stationaryLaw P π := by
          -- Proof comment: irreducibility makes the path-kernel mass of the shift-invariant event
          -- constant in the present state, hence equal to the stationary path-law mass.
          refine integral_congr_ae <| Filter.Eventually.of_forall fun ω ↦ ?_
          simpa [Q] using
            shiftInvariantEvent_pathKernel_value_eq_stationaryMass
              (P := P) (X := X) (p := p) hirr hπ hA hshiftA (X N ω)
    _ = (stationaryLaw P π).real AΩ * Q.real A := by
          rw [← MeasureTheory.integral_indicator hAΩ_ambient]
          simpa [smul_eq_mul] using
            (MeasureTheory.integral_indicator_const
              (μ := stationaryLaw P π) (Q.real A) hAΩ_ambient)
    _ = Q.real C * Q.real A := by
          rw [hQC]

/-- If two event pairs are close in symmetric difference, then the
correlation error of the original pair is controlled by the approximant correlation error and the
two approximation masses. -/
private lemma mixingErrorBound_ofSymmDiffApprox (P : Measure Ω) [IsProbabilityMeasure P]
    {A A' C C' : Set Ω}
    (hA : MeasurableSet A) (hA' : MeasurableSet A')
    (hC : MeasurableSet C) (hC' : MeasurableSet C') :
    abs (P.real (A ∩ C) - P.real A * P.real C) ≤
      abs (P.real (A' ∩ C') - P.real A' * P.real C') +
        (2 * P.real ((A \ A') ∪ (A' \ A)) +
          2 * P.real ((C \ C') ∪ (C' \ C))) := by
  have hInterSubsetA : (A ∩ C) ∆ (A' ∩ C) ⊆ A ∆ A' := by
    intro x hx
    simp only [Set.mem_symmDiff, Set.mem_inter_iff] at hx ⊢
    rcases hx with ⟨hxAC, hxA'C⟩ | ⟨hxA'C, hxAC⟩
    · by_cases hxA' : x ∈ A'
      · right
        refine ⟨hxA', ?_⟩
        intro hxA
        exact hxA'C ⟨hxA', hxAC.2⟩
      · exact Or.inl ⟨hxAC.1, hxA'⟩
    · by_cases hxA : x ∈ A
      · left
        refine ⟨hxA, ?_⟩
        intro hxA'
        exact hxAC ⟨hxA, hxA'C.2⟩
      · exact Or.inr ⟨hxA'C.1, hxA⟩
  have hInterSubsetC : (A' ∩ C) ∆ (A' ∩ C') ⊆ C ∆ C' := by
    intro x hx
    simp only [Set.mem_symmDiff, Set.mem_inter_iff] at hx ⊢
    rcases hx with ⟨hxA'C, hxA'C'⟩ | ⟨hxA'C', hxA'C⟩
    · by_cases hxC' : x ∈ C'
      · right
        refine ⟨hxC', ?_⟩
        intro hxC
        exact hxA'C' ⟨hxA'C.1, hxC'⟩
      · exact Or.inl ⟨hxA'C.2, hxC'⟩
    · by_cases hxC : x ∈ C
      · left
        refine ⟨hxC, ?_⟩
        intro hxC'
        exact hxA'C ⟨hxA'C'.1, hxC⟩
      · exact Or.inr ⟨hxA'C'.2, hxC⟩
  have hInterA :
      |P.real (A ∩ C) - P.real (A' ∩ C)| ≤ P.real (A ∆ A') := by
    -- Proof comment: first freeze the second event and only compare the first event.
    refine le_trans ?_ (measureReal_mono (μ := P) hInterSubsetA)
    simpa using
      (abs_measureReal_sub_le_measureReal_symmDiff (μ := P)
        (hs := (hA.inter hC).nullMeasurableSet) (ht := (hA'.inter hC).nullMeasurableSet))
  have hInterC :
      |P.real (A' ∩ C) - P.real (A' ∩ C')| ≤ P.real (C ∆ C') := by
    -- Proof comment: then freeze the approximating first event and compare the second one.
    refine le_trans ?_ (measureReal_mono (μ := P) hInterSubsetC)
    simpa using
      (abs_measureReal_sub_le_measureReal_symmDiff (μ := P)
        (hs := (hA'.inter hC).nullMeasurableSet) (ht := (hA'.inter hC').nullMeasurableSet))
  have hAErr :
      |P.real A - P.real A'| ≤ P.real (A ∆ A') := by
    simpa using
      (abs_measureReal_sub_le_measureReal_symmDiff (μ := P)
        (hs := hA.nullMeasurableSet) (ht := hA'.nullMeasurableSet))
  have hCErr :
      |P.real C - P.real C'| ≤ P.real (C ∆ C') := by
    simpa using
      (abs_measureReal_sub_le_measureReal_symmDiff (μ := P)
        (hs := hC.nullMeasurableSet) (ht := hC'.nullMeasurableSet))
  have hA_nonneg : 0 ≤ P.real A := by positivity
  have hA'_nonneg : 0 ≤ P.real A' := by positivity
  have hC_nonneg : 0 ≤ P.real C := by positivity
  have hC'_nonneg : 0 ≤ P.real C' := by positivity
  have hA_le_one : P.real A ≤ 1 := by
    simpa using (measureReal_mono (μ := P) (Set.subset_univ A) : P.real A ≤ P.real Set.univ)
  have hA'_le_one : P.real A' ≤ 1 := by
    simpa using (measureReal_mono (μ := P) (Set.subset_univ A') : P.real A' ≤ P.real Set.univ)
  have hC_le_one : P.real C ≤ 1 := by
    simpa using (measureReal_mono (μ := P) (Set.subset_univ C) : P.real C ≤ P.real Set.univ)
  have hProdA :
      |P.real A * P.real C - P.real A' * P.real C| ≤ P.real (A ∆ A') := by
    have hmul :
        P.real A * P.real C - P.real A' * P.real C =
          (P.real A - P.real A') * P.real C := by
      ring
    calc
      |P.real A * P.real C - P.real A' * P.real C|
          = |P.real A - P.real A'| * P.real C := by
              rw [hmul, abs_mul, abs_of_nonneg hC_nonneg]
      _ ≤ |P.real A - P.real A'| * 1 := by
            gcongr
      _ = |P.real A - P.real A'| := by ring
      _ ≤ P.real (A ∆ A') := hAErr
  have hProdC :
      |P.real A' * P.real C - P.real A' * P.real C'| ≤ P.real (C ∆ C') := by
    have hmul :
        P.real A' * P.real C - P.real A' * P.real C' =
          P.real A' * (P.real C - P.real C') := by
      ring
    calc
      |P.real A' * P.real C - P.real A' * P.real C'|
          = P.real A' * |P.real C - P.real C'| := by
              rw [hmul, abs_mul, abs_of_nonneg hA'_nonneg]
      _ ≤ 1 * |P.real C - P.real C'| := by
            gcongr
      _ = |P.real C - P.real C'| := by ring
      _ ≤ P.real (C ∆ C') := hCErr
  have hInter :
      |P.real (A ∩ C) - P.real (A' ∩ C')|
        ≤ P.real (A ∆ A') + P.real (C ∆ C') := by
    calc
      |P.real (A ∩ C) - P.real (A' ∩ C')|
          ≤ |P.real (A ∩ C) - P.real (A' ∩ C)| +
              |P.real (A' ∩ C) - P.real (A' ∩ C')| := by
                simpa using
                  (abs_sub_le (P.real (A ∩ C)) (P.real (A' ∩ C)) (P.real (A' ∩ C')))
      _ ≤ P.real (A ∆ A') + P.real (C ∆ C') := add_le_add hInterA hInterC
  have hProd :
      |P.real A' * P.real C' - P.real A * P.real C|
        ≤ P.real (A ∆ A') + P.real (C ∆ C') := by
    calc
      |P.real A' * P.real C' - P.real A * P.real C|
          ≤ |P.real A' * P.real C' - P.real A' * P.real C| +
              |P.real A' * P.real C - P.real A * P.real C| := by
                simpa [abs_sub_comm, add_comm, add_left_comm, add_assoc] using
                  (abs_sub_le (P.real A' * P.real C') (P.real A' * P.real C)
                    (P.real A * P.real C))
      _ ≤ P.real (C ∆ C') + P.real (A ∆ A') := by
            refine add_le_add ?_ ?_
            · simpa [abs_sub_comm] using hProdC
            · simpa [abs_sub_comm] using hProdA
      _ = P.real (A ∆ A') + P.real (C ∆ C') := by ring
  have hApproxCorr :
      |P.real (A' ∩ C') - P.real A * P.real C|
        ≤ |P.real (A' ∩ C') - P.real A' * P.real C'| +
            (P.real (A ∆ A') + P.real (C ∆ C')) := by
    calc
      |P.real (A' ∩ C') - P.real A * P.real C|
          ≤ |P.real (A' ∩ C') - P.real A' * P.real C'| +
              |P.real A' * P.real C' - P.real A * P.real C| := by
                simpa using
                  (abs_sub_le (P.real (A' ∩ C')) (P.real A' * P.real C')
                    (P.real A * P.real C))
      _ ≤ |P.real (A' ∩ C') - P.real A' * P.real C'| +
            (P.real (A ∆ A') + P.real (C ∆ C')) := by
              simpa [add_comm, add_left_comm, add_assoc] using
                add_le_add_left hProd
                  (|P.real (A' ∩ C') - P.real A' * P.real C'|)
  -- Proof comment: combine the intersection error, the approximant correlation term, and the
  -- product error into a single triangle-inequality estimate.
  calc
    |P.real (A ∩ C) - P.real A * P.real C|
        ≤ |P.real (A ∩ C) - P.real (A' ∩ C')| +
            |P.real (A' ∩ C') - P.real A * P.real C| := by
              simpa using
                (abs_sub_le (P.real (A ∩ C)) (P.real (A' ∩ C')) (P.real A * P.real C))
    _ ≤ (P.real (A ∆ A') + P.real (C ∆ C')) +
          (|P.real (A' ∩ C') - P.real A' * P.real C'| +
            (P.real (A ∆ A') + P.real (C ∆ C'))) := by
              exact add_le_add hInter hApproxCorr
    _ = |P.real (A' ∩ C') - P.real A' * P.real C'| +
          2 * P.real (A ∆ A') + 2 * P.real (C ∆ C') := by
            ring
    _ = |P.real (A' ∩ C') - P.real A' * P.real C'| +
          (2 * P.real ((A \ A') ∪ (A' \ A)) +
            2 * P.real ((C \ C') ∪ (C' \ C))) := by
              simp [Set.symmDiff_def, add_assoc, add_left_comm, add_comm]

/-- Every measurable shift-invariant event under the stationary path
law has mass `q` satisfying `q = q^2`. -/
private lemma shiftInvariantEvent_real_eq_sq_of_irreducible_positiveRecurrent
    (hirr : IsIrreducibleMarkovChain P X)
    {π : ProbabilityMeasure E}
    (hπ : Kernel.Invariant (discreteMatrixKernel p) π.toMeasure)
    {A : Set (ℕ → E)} (hA : MeasurableSet A) (hshiftA : Stream'.tail ⁻¹' A = A) :
    let Q : Measure (ℕ → E) := stationaryProcessPathLaw (p := p) P X π
    Q.real A = Q.real A * Q.real A := by
  let Q : Measure (ℕ → E) := stationaryProcessPathLaw (p := p) P X π
  have : IsProbabilityMeasure Q := by
    dsimp [Q]
    infer_instance
  have hdense : Q.MeasureDense (MeasureTheory.measurableCylinders (fun _ : ℕ ↦ E)) := by
    refine Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite
        (μ := Q)
        (𝒜 := MeasureTheory.measurableCylinders (fun _ : ℕ ↦ E))
        MeasureTheory.isSetAlgebra_measurableCylinders ?_
    simpa using!
      (MeasureTheory.generateFrom_measurableCylinders (α := fun _ : ℕ ↦ E)).symm
  have hsmall :
      ∀ ε > 0,
        |Q.real A - Q.real A * Q.real A| < ε := by
    intro ε hε
    let δ : ℝ := ε / 2
    have hδ : 0 < δ := by positivity
    rcases hdense.fin_meas_approx hA (measure_ne_top Q A) δ hδ with
      ⟨Aε, hAε_mem, -, hAε_close⟩
    let sA : Finset ℕ := MeasureTheory.measurableCylinders.finset hAε_mem
    let SA : Set ((i : sA) → E) := MeasureTheory.measurableCylinders.set hAε_mem
    have hAε_eq : Aε = MeasureTheory.cylinder sA SA :=
      MeasureTheory.measurableCylinders.eq_cylinder hAε_mem
    have hAε : MeasurableSet Aε := MeasurableSet.of_mem_measurableCylinders hAε_mem
    have hSA : MeasurableSet SA := MeasureTheory.measurableCylinders.measurableSet hAε_mem
    have hAε_closeReal : Q.real (A ∆ Aε) < δ := by
      simpa [Measure.real_def, δ] using ENNReal.toReal_lt_of_lt_ofReal hAε_close
    have hApproxBound :=
      mixingErrorBound_ofSymmDiffApprox (P := Q) hA hAε hA hA
    have hApproxZero :
        |Q.real (Aε ∩ A) - Q.real Aε * Q.real A| = 0 := by
      rw [hAε_eq]
      have hCyl :
          Q.real (MeasureTheory.cylinder sA SA ∩ A) =
            Q.real (MeasureTheory.cylinder sA SA) * Q.real A := by
        simpa [Q, sA, SA] using
          shiftInvariantEvent_cylinder_real_eq_product
            (P := P) (X := X) (p := p) hirr hπ hA hshiftA (s := sA) (A0 := SA) hSA
      simp [hCyl]
    have hsymmAA :
        (A \ A) ∪ (A \ A) = (∅ : Set (ℕ → E)) := by
      simp
    -- Proof comment: approximate the invariant event by a finite cylinder and use exact
    -- independence of invariant events from cylinders.
    calc
      |Q.real A - Q.real A * Q.real A|
          = |Q.real (A ∩ A) - Q.real A * Q.real A| := by simp
      _ ≤ |Q.real (Aε ∩ A) - Q.real Aε * Q.real A| +
            (2 * Q.real ((A \ Aε) ∪ (Aε \ A)) + 2 * Q.real ((A \ A) ∪ (A \ A))) := by
              simpa [add_assoc, add_left_comm, add_comm] using hApproxBound
      _ = 2 * Q.real (A ∆ Aε) := by
            rw [hApproxZero]
            simp [Set.symmDiff_def, hsymmAA]
      _ < ε := by
            dsimp [δ] at hAε_closeReal ⊢
            nlinarith
  have habs_zero : |Q.real A - Q.real A * Q.real A| = 0 := by
    by_contra hne
    have hpos : 0 < |Q.real A - Q.real A * Q.real A| := by
      exact lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
    exact (not_lt_of_ge le_rfl) (hsmall _ hpos)
  have hsub : Q.real A - Q.real A * Q.real A = 0 := abs_eq_zero.mp habs_zero
  linarith

/-- Under the stationary mixture law
`P_π = ∑ x, π{x} P_x` of an irreducible positive recurrent Markov chain, the induced canonical
process on `E^ℕ₀` is ergodic for the one-sided shift under its stationary path law. -/
theorem stationaryShift_ergodic
    (hirr : IsIrreducibleMarkovChain P X)
    {π : ProbabilityMeasure E}
    (hπ : Kernel.Invariant (discreteMatrixKernel p) π.toMeasure) :
    Ergodic (fun (s : ℕ → E) k ↦ Stream'.tail s k) (stationaryProcessPathLaw (p := p) P X π : Measure (ℕ → E)) := by
  let Q : Measure (ℕ → E) := stationaryProcessPathLaw (p := p) P X π
  have : IsProbabilityMeasure Q := by
    dsimp [Q]
    infer_instance
  have hPres : MeasurePreserving (fun (s : ℕ → E) k ↦ Stream'.tail s k) Q Q := by
    simpa [Q] using stationary_shift_measurePreserving (P := P) (X := X) (p := p) hπ
  refine { toMeasurePreserving := hPres, toPreErgodic := ?_ }
  refine ⟨?_⟩
  intro A hA hshiftA
  obtain ⟨A', hA', hAA', hshiftA'⟩ :=
    hPres.quasiMeasurePreserving.exists_preimage_eq_of_preimage_ae hA hshiftA
  have hmass : Q.real A' = Q.real A := congrArg ENNReal.toReal (measure_congr hAA')
  have hsq' : Q.real A' = Q.real A' * Q.real A' :=
    shiftInvariantEvent_real_eq_sq_of_irreducible_positiveRecurrent
      (P := P) (X := X) (p := p) hirr hπ hA' hshiftA'
  have hsq : Q.real A = Q.real A * Q.real A := by
    simpa only [hmass] using hsq'
  have hA_nonneg : 0 ≤ Q.real A := by
    exact MeasureTheory.measureReal_nonneg
  have hA_le_one : Q.real A ≤ 1 := by
    simpa using (MeasureTheory.measureReal_le_one (μ := Q) (s := A))
  have hZeroOrOne : Q.real A = 0 ∨ Q.real A = 1 := by
    have hmul : Q.real A * (1 - Q.real A) = 0 := by
      nlinarith [hsq]
    rcases eq_zero_or_eq_zero_of_mul_eq_zero hmul with hzero | hone
    · exact Or.inl hzero
    · exact Or.inr <| by linarith
  rcases hZeroOrOne with hA0 | hA1
  · exact Filter.eventuallyConst_set'.2 <| Or.inl <| ae_eq_empty.2 <|
      (MeasureTheory.measureReal_eq_zero_iff (μ := Q) (s := A)).mp hA0
  · have hA1_measure : Q A = 1 := by
      exact (ENNReal.toReal_eq_one_iff (Q A)).mp (by simpa [Measure.real] using hA1)
    have hA_compl : Q Aᶜ = 0 := by
      rw [measure_compl₀ hA (measure_ne_top Q A), IsProbabilityMeasure.measure_univ, hA1_measure,
        tsub_self]
    exact Filter.eventuallyConst_set'.2 <| Or.inr <| ae_eq_univ.2 hA_compl

/-- Aperiodicity forces the shifted row mass of every measurable path
event to converge to the stationary path-law mass of that event. -/
lemma realizationPathKernel_tail_tendsto_stationaryLaw_of_aperiodic
    (hirr : IsIrreducibleMarkovChain P X)
    {π : ProbabilityMeasure E}
    (hπ : Kernel.Invariant (discreteMatrixKernel p) (π : Measure E))
    (haper : IsAperiodic (discreteMatrixKernel p))
    {B : Set (ℕ → E)} (hB : MeasurableSet B) (x : E) :
    Tendsto
      (fun n : ℕ ↦
        (realizationPathKernel (p := p) P X x).real ((Stream'.tail^[n]) ⁻¹' B))
      atTop
      (𝓝 ((stationaryProcessPathLaw (p := p) P X π : Measure (ℕ → E)).real B)) := by
  have : IsMarkovKernel (discreteMatrixKernel p) := by
    simpa only [pow_one] using (inferInstance : IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X).semigroup.isMarkovKernel 1
  have : Kernel.IsIrreducible (Measure.count : Measure E) (discreteMatrixKernel p) :=
    hirr.isCountIrreducible (κ := discreteMatrixKernel p)
  let f : E → ℝ := fun y : E ↦ (realizationPathKernel (p := p) P X y).real B
  have hf_meas : Measurable f := by
    -- Proof comment: the row mass of a measurable path event varies measurably with the start
    -- state.
    exact ((realizationPathKernel (p := p) P X).measurable_coe hB).ennreal_toReal
  have hf_bound : ∀ y : E, ‖f y‖ ≤ 1 := by
    intro y
    have hnonneg : 0 ≤ f y := by
      exact MeasureTheory.measureReal_nonneg
    have hle : f y ≤ 1 := by
      simpa [f] using
        (MeasureTheory.measureReal_le_one
          (μ := realizationPathKernel (p := p) P X y) (s := B))
    rw [Real.norm_of_nonneg hnonneg]
    exact hle
  have htv :
      Tendsto
        (fun n : ℕ ↦ 2 * totalVariationDistance (nStepLaw p (diracProba x) n) π)
        atTop (𝓝 0) := by
    simpa [nStepLaw, Kernel.compProbabilityMeasure] using
      (Filter.Tendsto.const_mul (2 : ℝ)
        (Kernel.tendsto_totalVariation_of_aperiodic (discreteMatrixKernel p) π hπ haper
          (diracProba x)))
  have hbound :
      ∀ n : ℕ,
        |(realizationPathKernel (p := p) P X x).real ((Stream'.tail^[n]) ⁻¹' B) -
            (stationaryProcessPathLaw (p := p) P X π : Measure (ℕ → E)).real B| ≤
          2 * totalVariationDistance (nStepLaw p (diracProba x) n) π := by
    intro n
    have hrow :
        ((nStepLaw p (diracProba x) n : ProbabilityMeasure E) : Measure E) =
          ((discreteMatrixKernel p ^ n) x) := by
      change Measure.bind (Measure.dirac x) (discreteMatrixKernel p ^ n) = _
      exact Measure.dirac_bind (Kernel.measurable _) x
    -- Proof comment: both target masses are averages of the same bounded observable `f`; the
    -- total-variation estimate controls the gap between the evolving state law and `π`.
    calc
      |(realizationPathKernel (p := p) P X x).real ((Stream'.tail^[n]) ⁻¹' B) -
          (stationaryProcessPathLaw (p := p) P X π : Measure (ℕ → E)).real B|
          =
            |∫ y, f y ∂((discreteMatrixKernel p ^ n) x) -
                ∫ y, f y ∂(π : Measure E)| := by
              rw [realizationPathKernel_iterateTail_real_eq_kernelAverage
                    (p := p) (P := P) (X := X) hB x n,
                  stationaryProcessPathLaw_real_eq_integral
                    (P := P) (X := X) (p := p) (π := π) hB]
      _ =
          |∫ y, f y ∂((nStepLaw p (diracProba x) n : ProbabilityMeasure E) : Measure E) -
              ∫ y, f y ∂(π : Measure E)| := by
            rw [hrow]
      _ ≤ 2 * totalVariationDistance (nStepLaw p (diracProba x) n) π := by
            exact integral_sub_abs_le_two_mul_totalVariationDistance
              (μ := nStepLaw p (diracProba x) n) (ν := π) hf_meas hf_bound
  have habs :
      Tendsto
        (fun n : ℕ ↦
          |(realizationPathKernel (p := p) P X x).real ((Stream'.tail^[n]) ⁻¹' B) -
              (stationaryProcessPathLaw (p := p) P X π : Measure (ℕ → E)).real B|)
        atTop (𝓝 0) := by
    exact squeeze_zero (fun _ ↦ abs_nonneg _) hbound htv
  -- Proof comment: convergence of the absolute gap is exactly convergence to the stationary
  -- path-law mass.
  exact (tendsto_iff_dist_tendsto_zero.2 <| by simpa [Real.dist_eq] using habs)

/-- A shifted finite-cylinder correlation under the stationary path law
can be rewritten as a history/future event under the stationary realization law. -/
private lemma stationaryCylinder_shiftedTail_eq_historyFuture
    {π : ProbabilityMeasure E}
    (hπ : Kernel.Invariant (discreteMatrixKernel p) (π : Measure E))
    {s : Finset ℕ} {A0 : Set (s → E)} (hA0 : MeasurableSet A0)
    {B : Set (ℕ → E)} (hB : MeasurableSet B) (n : ℕ) :
    let Q : Measure (ℕ → E) := stationaryProcessPathLaw (p := p) P X π
    let A : Set (ℕ → E) := MeasureTheory.cylinder s A0
    let traj : Ω → ℕ → E := fun ω : Ω ↦ fun k : ℕ ↦ X k ω
    let N : ℕ := s.sup id
    let AΩ : Set Ω := traj ⁻¹' A
    Q.real (A ∩ (Stream'.tail^[N + n]) ⁻¹' B) =
      (stationaryLaw P π).real
        (AΩ ∩ (futurePath X N) ⁻¹' ((Stream'.tail^[n]) ⁻¹' B)) := by
  let Q : Measure (ℕ → E) := stationaryProcessPathLaw (p := p) P X π
  let A : Set (ℕ → E) := MeasureTheory.cylinder s A0
  let traj : Ω → ℕ → E := fun ω : Ω ↦ fun k : ℕ ↦ X k ω
  let N : ℕ := s.sup id
  let AΩ : Set Ω := traj ⁻¹' A
  have hA : MeasurableSet A := by
    -- Proof comment: a finite cylinder is measurable because it is the preimage of its base set
    -- under the finite restriction map.
    simpa [A, MeasureTheory.cylinder] using!
      hA0.preimage (Finset.measurable_restrict s)
  have hShiftB := (Stream'.measurable_tail (α := E)).iterate (N + n) hB
  -- Proof comment: unfold the stationary path law once, then identify the pulled-back tail event
  -- with the corresponding future-path event at time `N`.
  calc
    Q.real (A ∩ (Stream'.tail^[N + n]) ⁻¹' B)
        = (stationaryLaw P π).real
            (traj ⁻¹' (A ∩ (Stream'.tail^[N + n]) ⁻¹' B)) := by
              simpa [Q, traj] using!
                congrArg ENNReal.toReal
                  (stationaryProcessPathLaw_apply
                    (P := P) (X := X) (p := p) π (A := A ∩ (Stream'.tail^[N + n]) ⁻¹' B)
                    (hA := hA.inter hShiftB))
    _ = (stationaryLaw P π).real
          (AΩ ∩ (futurePath X N) ⁻¹' ((Stream'.tail^[n]) ⁻¹' B)) := by
            have hpre :
                traj ⁻¹' (A ∩ (Stream'.tail^[N + n]) ⁻¹' B) =
                  AΩ ∩ (futurePath X N) ⁻¹' ((Stream'.tail^[n]) ⁻¹' B) := by
              calc
                traj ⁻¹' (A ∩ (Stream'.tail^[N + n]) ⁻¹' B)
                    = traj ⁻¹' A ∩ traj ⁻¹' ((Stream'.tail^[N + n]) ⁻¹' B) := by
                        rw [Set.preimage_inter]
                _ = AΩ ∩ traj ⁻¹' ((Stream'.tail^[N + n]) ⁻¹' B) := by
                      rfl
                _ = AΩ ∩ (futurePath X (N + n)) ⁻¹' B := by
                      have h := futurePathPreimage_iterateTail_eq (X := X) 0 (N + n) B
                      rw [Nat.zero_add] at h
                      exact congrArg (fun s : Set Ω ↦ AΩ ∩ s) h
                _ = AΩ ∩ (futurePath X N) ⁻¹' ((Stream'.tail^[n]) ⁻¹' B) := by
                      rw [futurePathPreimage_iterateTail_eq
                        (X := X) (N := N) (n := n) (B := B)]
            rw [hpre]

/-- Under the stationary realization law, the correlation of a history
event with a far-future path event converges to the product of the corresponding stationary
masses when the chain is aperiodic. -/
private lemma historyEvent_shiftedTail_real_tendsto_product_of_aperiodic
    (hirr : IsIrreducibleMarkovChain P X)
    {π : ProbabilityMeasure E}
    (hπ : Kernel.Invariant (discreteMatrixKernel p) (π : Measure E))
    (haper : IsAperiodic (discreteMatrixKernel p))
    {N : ℕ} {AΩ : Set Ω}
    (hAΩ : MeasurableSet[generatedFiltrationSpace X N] AΩ)
    {B : Set (ℕ → E)} (hB : MeasurableSet B) :
    let Q : Measure (ℕ → E) := stationaryProcessPathLaw (p := p) P X π
    Tendsto
      (fun n : ℕ ↦
        (stationaryLaw P π).real
          (AΩ ∩ (futurePath X N) ⁻¹' ((Stream'.tail^[n]) ⁻¹' B)))
      atTop
      (𝓝 ((stationaryLaw P π).real AΩ * Q.real B)) := by
  let Q : Measure (ℕ → E) := stationaryProcessPathLaw (p := p) P X π
  let μ : Measure Ω := stationaryLaw P π
  let f : ℕ → Ω → ℝ := fun n ω ↦
    (realizationPathKernel (p := p) P X (X N ω)).real ((Stream'.tail^[n]) ⁻¹' B)
  let hReal :
      IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X :=
    inferInstance
  have hgenerated_le : generatedFiltrationSpace X N ≤ ‹MeasurableSpace Ω› := by
    rw [generatedFiltrationSpace_eq_processPrefix_comap X N]
    exact (measurable_processPrefix X hReal.measurable_process N).comap_le
  have hAΩ_ambient : MeasurableSet AΩ := hgenerated_le AΩ hAΩ
  have hf_meas :
      ∀ n : ℕ, AEStronglyMeasurable (f n) (μ.restrict AΩ) := by
    intro n
    have hmeas :
        Measurable fun ω : Ω ↦
          (realizationPathKernel (p := p) P X (X N ω)).real ((Stream'.tail^[n]) ⁻¹' B) := by
      -- Proof comment: row masses of measurable shifted events vary measurably with the current
      -- state at time `N`.
      exact
        (((realizationPathKernel (p := p) P X).measurable_coe
          ((Stream'.measurable_tail (α := E)).iterate n hB)).ennreal_toReal).comp
          (hReal.measurable_process N)
    exact hmeas.aestronglyMeasurable
  have hf_bound :
      ∀ n : ℕ, ∀ᵐ ω ∂(μ.restrict AΩ), ‖f n ω‖ ≤ 1 := by
    intro n
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    have hnonneg : 0 ≤ f n ω := MeasureTheory.measureReal_nonneg
    have hle : f n ω ≤ 1 := by
      simpa [f] using
        (MeasureTheory.measureReal_le_one
          (μ := realizationPathKernel (p := p) P X (X N ω))
          (s := (Stream'.tail^[n]) ⁻¹' B))
    simpa [Real.norm_of_nonneg hnonneg] using hle
  have hf_lim :
      ∀ᵐ ω ∂(μ.restrict AΩ), Tendsto (fun n : ℕ ↦ f n ω) atTop (𝓝 (Q.real B)) := by
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    -- Proof comment: aperiodicity makes the shifted row mass from the current state converge to
    -- the stationary path-law mass.
    simpa [Q, f] using
      realizationPathKernel_tail_tendsto_stationaryLaw_of_aperiodic
        (P := P) (X := X) (p := p) hirr hπ haper hB (X N ω)
  have hDCT :
      Tendsto (fun n : ℕ ↦ ∫ ω, f n ω ∂(μ.restrict AΩ)) atTop
        (𝓝 (∫ ω, Q.real B ∂(μ.restrict AΩ))) := by
    -- Proof comment: the integrands are uniformly bounded by `1`, so dominated convergence
    -- applies on the restricted stationary realization law.
    exact MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun _ : Ω ↦ (1 : ℝ))
      hf_meas
      (integrable_const (1 : ℝ))
      hf_bound
      hf_lim
  have hRewrite :
      ∀ n : ℕ,
        (stationaryLaw P π).real
            (AΩ ∩ (futurePath X N) ⁻¹' ((Stream'.tail^[n]) ⁻¹' B)) =
          ∫ ω, f n ω ∂(μ.restrict AΩ) := by
    intro n
    -- Proof comment: rewrite the history/future event by the stationary-law path-kernel integral
    -- formula, then view the set integral as an integral over the restricted measure.
    calc
      (stationaryLaw P π).real
          (AΩ ∩ (futurePath X N) ⁻¹' ((Stream'.tail^[n]) ⁻¹' B))
          = ∫ ω in AΩ, f n ω ∂μ := by
              simpa [μ, f] using!
                stationaryLaw_history_future_real_eq_integral
                  (P := P) (X := X) (p := p) (π := π) (N := N)
                  (AΩ := AΩ) hAΩ ((Stream'.measurable_tail (α := E)).iterate n hB)
      _ = ∫ ω, f n ω ∂(μ.restrict AΩ) := by
            rfl
  have hLimitConst :
      ∫ ω, Q.real B ∂(μ.restrict AΩ) = (stationaryLaw P π).real AΩ * Q.real B := by
    rw [← MeasureTheory.integral_indicator hAΩ_ambient]
    simpa [μ, smul_eq_mul] using
      (MeasureTheory.integral_indicator_const
        (μ := stationaryLaw P π) (Q.real B) hAΩ_ambient)
  have hMain :
      Tendsto
        (fun n : ℕ ↦
          (stationaryLaw P π).real
            (AΩ ∩ (futurePath X N) ⁻¹' ((Stream'.tail^[n]) ⁻¹' B)))
        atTop
        (𝓝 ((stationaryLaw P π).real AΩ * Q.real B)) := by
    have hDCT' :
        Tendsto (fun n : ℕ ↦ ∫ ω, f n ω ∂(μ.restrict AΩ)) atTop
          (𝓝 ((stationaryLaw P π).real AΩ * Q.real B)) := by
      simpa [hLimitConst] using hDCT
    exact Tendsto.congr'
      (Filter.Eventually.of_forall fun n ↦ (hRewrite n).symm)
      hDCT'
  simpa [Q] using hMain

/-- If the first event is a finite cylinder, then its shifted
correlation with any measurable target event converges to the product of the stationary masses
when the chain is aperiodic. -/
private lemma finiteCylinder_shiftCorrelation_tendsto_product_of_aperiodic
    (hirr : IsIrreducibleMarkovChain P X)
    {π : ProbabilityMeasure E}
    (hπ : Kernel.Invariant (discreteMatrixKernel p) (π : Measure E))
    (haper : IsAperiodic (discreteMatrixKernel p))
    {s : Finset ℕ} {A0 : Set (s → E)} (hA0 : MeasurableSet A0)
    {B : Set (ℕ → E)} (hB : MeasurableSet B) :
    let Q : Measure (ℕ → E) := stationaryProcessPathLaw (p := p) P X π
    let A : Set (ℕ → E) := MeasureTheory.cylinder s A0
    Tendsto (fun n : ℕ ↦ Q.real (A ∩ (Stream'.tail^[n]) ⁻¹' B)) atTop
      (𝓝 (Q.real A * Q.real B)) := by
  let Q : Measure (ℕ → E) := stationaryProcessPathLaw (p := p) P X π
  let A : Set (ℕ → E) := MeasureTheory.cylinder s A0
  let traj : Ω → ℕ → E := fun ω : Ω ↦ fun k : ℕ ↦ X k ω
  let N : ℕ := s.sup id
  let AΩ : Set Ω := traj ⁻¹' A
  have hAΩ :
      MeasurableSet[generatedFiltrationSpace X N] AΩ := by
    simpa [AΩ, A, traj, N] using
      cylinderTrajectoryPreimage_measurableInFiltration (X := X) (s := s) (A0 := A0) hA0
  have hA :
      MeasurableSet A := by
    simpa [A, MeasureTheory.cylinder] using! hA0.preimage (Finset.measurable_restrict s)
  have hQA :
      Q.real A = (stationaryLaw P π).real AΩ := by
    simpa [Q, A, AΩ, traj] using!
      congrArg ENNReal.toReal
        (stationaryProcessPathLaw_apply
          (P := P) (X := X) (p := p) π (A := A) hA)
  have hShifted :
      Tendsto (fun n : ℕ ↦ Q.real (A ∩ (Stream'.tail^[N + n]) ⁻¹' B)) atTop
        (𝓝 (Q.real A * Q.real B)) := by
    have hHist :
        Tendsto
          (fun n : ℕ ↦
            (stationaryLaw P π).real
              (AΩ ∩ (futurePath X N) ⁻¹' ((Stream'.tail^[n]) ⁻¹' B)))
          atTop
          (𝓝 ((stationaryLaw P π).real AΩ * Q.real B)) := by
      simpa [Q] using
        historyEvent_shiftedTail_real_tendsto_product_of_aperiodic
          (P := P) (X := X) (p := p) hirr hπ haper (N := N) (AΩ := AΩ) hAΩ (B := B) hB
    have hRewrite :
        ∀ n : ℕ,
          Q.real (A ∩ (Stream'.tail^[N + n]) ⁻¹' B) =
            (stationaryLaw P π).real
              (AΩ ∩ (futurePath X N) ⁻¹' ((Stream'.tail^[n]) ⁻¹' B)) := by
      intro n
      simpa [Q, A, traj, N, AΩ] using
        stationaryCylinder_shiftedTail_eq_historyFuture
          (P := P) (X := X) (p := p) (π := π) hπ (s := s) (A0 := A0) hA0 (B := B) hB n
    have hMain :
        Tendsto (fun n : ℕ ↦ Q.real (A ∩ (Stream'.tail^[N + n]) ⁻¹' B)) atTop
          (𝓝 ((stationaryLaw P π).real AΩ * Q.real B)) := by
      exact Tendsto.congr' (Filter.Eventually.of_forall fun n ↦ (hRewrite n).symm) hHist
    simpa [hQA] using hMain
  -- Route correction: prove the `N`-shifted sequence converges first, then remove the finite
  -- prefix by an explicit tail argument on `ℕ`.
  refine Metric.tendsto_atTop.2 ?_
  intro ε hε
  rcases Metric.tendsto_atTop.1 hShifted ε hε with ⟨M, hM⟩
  refine ⟨N + M, ?_⟩
  intro n hn
  have hNn : N ≤ n := le_trans (Nat.le_add_right N M) hn
  let m : ℕ := n - N
  have hn_eq : n = N + m := by
    dsimp [m]
    exact (Nat.add_sub_of_le hNn).symm
  have hMm : M ≤ m := by
    have haux : N + M ≤ n := hn
    have haux' : N + M ≤ N + m := by
      simpa [hn_eq] using haux
    exact Nat.add_le_add_iff_left.mp haux'
  have htail : |Q.real (A ∩ (Stream'.tail^[N + m]) ⁻¹' B) - Q.real A * Q.real B| < ε :=
    hM m hMm
  simpa [hn_eq] using! htail

/-- Under the stationary mixture law of an irreducible positive recurrent
Markov chain, the induced canonical process on `E^ℕ₀` is strongly mixing for the one-sided shift
exactly when the transition kernel is aperiodic. -/
theorem stationaryShift_stronglyMixing_iff_aperiodic
    (hirr : IsIrreducibleMarkovChain P X)
    {π : ProbabilityMeasure E}
    (hπ : Kernel.Invariant (discreteMatrixKernel p) π.toMeasure) :
    IsStronglyMixing (fun (s : ℕ → E) k ↦ Stream'.tail s k)
      (stationaryProcessPathLaw (p := p) P X π : Measure (ℕ → E)) ↔
      IsAperiodic (discreteMatrixKernel p) := by
  constructor
  · intro hmix
    classical
    by_contra haper
    let Q : Measure (ℕ → E) := (stationaryProcessPathLaw (p := p) P X π : Measure (ℕ → E))
    obtain ⟨x, hxPeriod⟩ : ∃ x : E, statePeriod (discreteMatrixKernel p) x ≠ 1 := by
      simpa [IsAperiodic, HasPeriod] using haper
    let Ax : Set (ℕ → E) := {ω | ω 0 = x}
    have hAx_meas : MeasurableSet Ax := by
      -- Proof comment: the obstruction event depends only on the zeroth coordinate.
      change MeasurableSet ((Function.eval 0 : (ℕ → E) → E) ⁻¹' ({x} : Set E))
      exact (measurable_pi_apply 0 : Measurable (Function.eval 0 : (ℕ → E) → E))
        (measurableSet_singleton x)
    have hπx_pos : 0 < π {x} :=
      invariantDistribution_apply_singleton_pos (P := P) (X := X) hirr hπ x
    have hAx_mass : Q Ax = π {x} := by
      -- Proof comment: the correlation lemma with `n = 0` identifies the singleton event mass.
      have hzeroCorr :
          Q Ax = π {x} * ((discreteMatrixKernel p ^ 0) x) ({x} : Set E) := by
        have hc := zeroCoordinateSingletonCorrelation_eq_invariantMass_mul_stepMass
          (P := P) (X := X) (p := p) (π := π) x 0
        change Q (Ax ∩ (Stream'.tail^[0]) ⁻¹' Ax) = _ at hc
        have hSet : (Stream'.tail^[0]) ⁻¹' Ax = Ax := rfl
        have hInter : Ax ∩ (Stream'.tail^[0]) ⁻¹' Ax = Ax :=
          (congrArg (fun T ↦ Ax ∩ T) hSet).trans (Set.inter_self Ax)
        exact (congrArg (fun T ↦ Q T) hInter).symm.trans hc
      have hpowZero :
          ((discreteMatrixKernel p ^ 0) x) ({x} : Set E) = 1 := by
        change (Kernel.id x) ({x} : Set E) = 1
        simp [Kernel.id_apply]
      calc
        Q Ax = π {x} * ((discreteMatrixKernel p ^ 0) x) ({x} : Set E) := hzeroCorr
        _ = π {x} * 1 := by rw [hpowZero]
        _ = π {x} := by simp
    have hAx_real_pos : 0 < Q.real Ax := by
      rw [MeasureTheory.measureReal_def, hAx_mass]
      exact ENNReal.toReal_pos
        (by simpa using hπx_pos.ne')
        (by simpa using measure_ne_top (μ := (π : Measure E)) ({x} : Set E))
    have hzero_far :
        ∀ N : ℕ, ∃ n ≥ N, Q (Ax ∩ (Stream'.tail^[n]) ⁻¹' Ax) = 0 := by
      intro N
      by_cases hperiod_zero : statePeriod (discreteMatrixKernel p) x = 0
      · let m : ℕ := N + 1
        refine ⟨m, Nat.le_succ _, ?_⟩
        have hndvd : ¬ statePeriod (discreteMatrixKernel p) x ∣ (N + 1) := by
          simp [hperiod_zero]
        have hreturn_zero :
            ((discreteMatrixKernel p ^ m) x) ({x} : Set E) = 0 := by
          by_contra hreturn_ne_zero
          have hmem : m ∈ positiveTransitionStepSet (discreteMatrixKernel p) x x := by
            simpa [mem_positiveTransitionStepSet_iff] using
              (bot_lt_iff_ne_bot.mpr hreturn_ne_zero)
          exact hndvd (statePeriod_dvd_of_mem_positiveTransitionStepSet
            (discreteMatrixKernel p) x hmem)
        simpa [Q, Ax, m, hreturn_zero] using
          zeroCoordinateSingletonCorrelation_eq_invariantMass_mul_stepMass
            (P := P) (X := X) (p := p) (π := π) x m
      · let n : ℕ := N * statePeriod (discreteMatrixKernel p) x + 1
        refine ⟨n, ?_, ?_⟩
        · have hperiod_pos : 0 < statePeriod (discreteMatrixKernel p) x :=
            Nat.pos_of_ne_zero hperiod_zero
          exact le_trans (Nat.le_mul_of_pos_right N hperiod_pos) (Nat.le_succ _)
        have hndvd : ¬ statePeriod (discreteMatrixKernel p) x ∣ n := by
          -- Proof comment: a divisor of `N * period + 1` would also divide `1`, forcing period
          -- `1`, contrary to the chosen periodic obstruction state.
          intro hdvd
          have hmod_zero : n % statePeriod (discreteMatrixKernel p) x = 0 :=
            Nat.mod_eq_zero_of_dvd hdvd
          have hlt : 1 < statePeriod (discreteMatrixKernel p) x := by
            omega
          have hmod_one : n % statePeriod (discreteMatrixKernel p) x = 1 := by
            simp [n, Nat.add_mod, Nat.mul_mod_right, Nat.mod_eq_of_lt hlt]
          omega
        have hreturn_zero :
            ((discreteMatrixKernel p ^ n) x) ({x} : Set E) = 0 := by
          by_contra hreturn_ne_zero
          have hmem : n ∈ positiveTransitionStepSet (discreteMatrixKernel p) x x := by
            simpa [mem_positiveTransitionStepSet_iff] using
              (bot_lt_iff_ne_bot.mpr hreturn_ne_zero)
          exact hndvd (statePeriod_dvd_of_mem_positiveTransitionStepSet
            (discreteMatrixKernel p) x hmem)
        simpa [Q, Ax, n, hreturn_zero] using
          zeroCoordinateSingletonCorrelation_eq_invariantMass_mul_stepMass
            (P := P) (X := X) (p := p) (π := π) x n
    have hlimit := hmix Ax Ax hAx_meas hAx_meas
    have hhalf_pos : 0 < Q.real Ax * Q.real Ax / 2 := by
      positivity
    rcases Metric.tendsto_atTop.1 hlimit (Q.real Ax * Q.real Ax / 2) hhalf_pos with ⟨N, hN⟩
    rcases hzero_far N with ⟨n, hnN, hzero⟩
    have hclose := hN n hnN
    have htarget_nonneg : 0 ≤ Q.real Ax * Q.real Ax := by positivity
    have hcontra : Q.real Ax * Q.real Ax < Q.real Ax * Q.real Ax / 2 := by
      have hzero_real :
          Q.real (Ax ∩ (Stream'.tail^[n]) ⁻¹' Ax) = 0 := by
        rw [MeasureTheory.measureReal_def, hzero]
        simp
      rw [hzero_real] at hclose
      have hclose' : |0 - (Q.real Ax * Q.real Ax)| < Q.real Ax * Q.real Ax / 2 := by
        simpa [Real.dist_eq] using! hclose
      simpa [sub_eq_add_neg, abs_neg, abs_of_nonneg htarget_nonneg] using hclose'
    linarith
  · intro haper
    let Q : Measure (ℕ → E) := (stationaryProcessPathLaw (p := p) P X π : Measure (ℕ → E))
    have : IsProbabilityMeasure Q := by
      dsimp [Q]
      infer_instance
    have hPres : MeasurePreserving (fun (s : ℕ → E) k ↦ Stream'.tail s k) Q Q := by
      -- Proof comment: the stationary path law is already known to be shift-invariant.
      simpa [Q] using stationary_shift_measurePreserving (P := P) (X := X) (p := p) hπ
    intro A B hA hB
    have hdense : Q.MeasureDense (MeasureTheory.measurableCylinders (fun _ : ℕ ↦ E)) := by
      -- Proof comment: finite-coordinate cylinders form a measure-dense set algebra on the path
      -- space, exactly as in the Bernoulli-shift approximation shell.
      refine Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite
          (μ := Q)
          (𝒜 := MeasureTheory.measurableCylinders (fun _ : ℕ ↦ E))
          MeasureTheory.isSetAlgebra_measurableCylinders ?_
      simpa using!
        (MeasureTheory.generateFrom_measurableCylinders (α := fun _ : ℕ ↦ E)).symm
    refine Metric.tendsto_atTop.2 ?_
    intro ε hε
    let δ : ℝ := ε / 4
    have hδ : 0 < δ := by
      positivity
    rcases hdense.fin_meas_approx hA (measure_ne_top Q A) δ hδ with
      ⟨Aε, hAε_mem, -, hAε_close⟩
    let sA : Finset ℕ := MeasureTheory.measurableCylinders.finset hAε_mem
    let SA : Set ((i : sA) → E) := MeasureTheory.measurableCylinders.set hAε_mem
    have hAε_eq : Aε = MeasureTheory.cylinder sA SA :=
      MeasureTheory.measurableCylinders.eq_cylinder hAε_mem
    have hAε : MeasurableSet Aε := MeasurableSet.of_mem_measurableCylinders hAε_mem
    have hSA : MeasurableSet SA := MeasureTheory.measurableCylinders.measurableSet hAε_mem
    have hAε_limit :
        Tendsto (fun n : ℕ ↦ Q.real (Aε ∩ (Stream'.tail^[n]) ⁻¹' B)) atTop
          (𝓝 (Q.real Aε * Q.real B)) := by
      rw [hAε_eq]
      simpa [Q, sA, SA] using
        finiteCylinder_shiftCorrelation_tendsto_product_of_aperiodic
          (P := P) (X := X) (p := p) hirr hπ haper (s := sA) (A0 := SA) hSA (B := B) hB
    have hAε_closeReal : Q.real (A ∆ Aε) < δ := by
      simpa [Measure.real_def, δ] using ENNReal.toReal_lt_of_lt_ofReal hAε_close
    have hhalf_pos : 0 < ε / 2 := by positivity
    rcases Metric.tendsto_atTop.1 hAε_limit (ε / 2) hhalf_pos with ⟨N, hN⟩
    refine ⟨N, ?_⟩
    intro n hn
    have hPreB := hB.preimage (hPres.iterate n).measurable
    have hPreBReal : Q.real ((Stream'.tail^[n]) ⁻¹' B) = Q.real B := by
      simpa [Measure.real_def] using
        congrArg ENNReal.toReal
          ((hPres.iterate n).measure_preimage (s := B) hB.nullMeasurableSet)
    have hApproxBound :=
      mixingErrorBound_ofSymmDiffApprox (P := Q) hA hAε hPreB hPreB
    have hApproxClose :
        |Q.real (Aε ∩ (Stream'.tail^[n]) ⁻¹' B) - Q.real Aε * Q.real B| < ε / 2 := by
      simpa [Real.dist_eq] using hN n hn
    have hsymmA :
        (A \ Aε) ∪ (Aε \ A) = A ∆ Aε := by
      ext x
      simp [Set.mem_symmDiff]
    -- Proof comment: approximate only the left event by a cylinder, keep the right event fixed,
    -- and absorb the single symmetric-difference error into the final `ε`-estimate.
    calc
      |Q.real (A ∩ (Stream'.tail^[n]) ⁻¹' B) - Q.real A * Q.real B|
          = |Q.real (A ∩ (Stream'.tail^[n]) ⁻¹' B) -
              Q.real A * Q.real ((Stream'.tail^[n]) ⁻¹' B)| := by
                rw [hPreBReal]
      _ ≤ |Q.real (Aε ∩ (Stream'.tail^[n]) ⁻¹' B) -
            Q.real Aε * Q.real ((Stream'.tail^[n]) ⁻¹' B)| +
            (2 * Q.real ((A \ Aε) ∪ (Aε \ A)) +
              2 * Q.real ((((Stream'.tail^[n]) ⁻¹' B) \ ((Stream'.tail^[n]) ⁻¹' B)) ∪
                (((Stream'.tail^[n]) ⁻¹' B) \ ((Stream'.tail^[n]) ⁻¹' B)))) := by
              simpa [add_assoc, add_left_comm, add_comm] using hApproxBound
      _ = |Q.real (Aε ∩ (Stream'.tail^[n]) ⁻¹' B) - Q.real Aε * Q.real B| +
            2 * Q.real (A ∆ Aε) := by
              rw [hPreBReal]
              simp [hsymmA]
      _ < ε := by
            dsimp [δ] at hAε_closeReal ⊢
            nlinarith

end ProbabilityTheory

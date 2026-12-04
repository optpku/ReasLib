/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Xuanzhi Ren
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@cdaedff51aa8473d10341ae5afb27386db4d11c1:ReasBook/Books/ProbabilityTheory_Klenke_2020/README.md (formalization contributor).
-/

module

public import ReasLib.Probability.EmpiricalDistribution
public import ReasLib.Probability.Process.Markov.PathErgodicity
import ReasLib.Data.Stream.Iterate
import ReasLib.Dynamics.BirkhoffSum.Convergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Occupation frequencies of Markov chains

For an irreducible countable-state Markov chain under its stationary
law, the empirical fraction of visits to a state converges almost surely
to the invariant probability of that state. The theorem uses a
realization whose coordinates are iterates of the time shift. The proof
applies the ergodic theorem to the time-zero singleton indicator on path
space and transfers the resulting Birkhoff averages to the realization.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 20.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory Topology

noncomputable section

universe u v

namespace ProbabilityTheory

variable {E : Type u} {Ω : Type v}

section

variable [MeasurableSpace E] [DiscreteMeasurableSpace E] [Countable E]
variable [MeasurableSpace Ω]
variable {p : E → E → ℝ≥0∞} {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E} {τ : Ω → Ω}
variable [IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X]

/-- When `X n = X 0 ∘ τ^[n]` for every `n`, the empirical mass of `{x}` in the first
`n + 1` observations equals the real Birkhoff average of the time-zero singleton indicator
along `τ`, converted to `NNReal`. -/
private lemma empiricalDistributionSingleton_eq_ofReal_birkhoffAverageZeroIndicator
    (hshift : ∀ n : ℕ, X n = X 0 ∘ τ^[n]) (x : E) (n : ℕ) (ω : Ω) :
    (empiricalDistribution (Nat.succPNat n) (fun i ↦ X i) ω) {x} =
      Real.toNNReal
        (birkhoffAverage ℝ τ
          (fun ω' ↦ ({x} : Set E).indicator (fun _ ↦ (1 : ℝ)) (X 0 ω'))
          (n + 1) ω) := by
  have hEmpirical :
      (empiricalDistribution (Nat.succPNat n) (fun i ↦ X i) ω : Measure E) =
        ((n + 1 : ℕ) : ENNReal)⁻¹ • ∑ i : Fin (n + 1), Measure.dirac (X i ω) := by
    exact empiricalDistribution_toMeasure (Nat.succPNat n) (fun i ↦ X i) ω
  have hInv :
      ((n + 1 : ℕ) : ENNReal)⁻¹ = ENNReal.ofReal ((n + 1 : ℝ)⁻¹) := by
    have hpos : (0 : ℝ) < n + 1 := by positivity
    have hcast : ((n + 1 : ℕ) : ENNReal) = ENNReal.ofReal (n + 1 : ℝ) := by
      simpa using (ENNReal.ofReal_natCast (n + 1)).symm
    rw [hcast]
    exact (ENNReal.ofReal_inv_of_pos hpos).symm
  have hDirac :
      ∀ i : Fin (n + 1),
        (Measure.dirac (X i ω)) {x} =
          ENNReal.ofReal
            ((({x} : Set E).indicator (fun _ ↦ (1 : ℝ))) (X 0 ((τ^[i]) ω))) := by
    intro i
    have hi : X i ω = X 0 ((τ^[i]) ω) := by
      simpa [Function.comp] using congrFun (hshift i) ω
    by_cases hx : X 0 ((τ^[i]) ω) = x
    · simp [Measure.dirac_apply', hi, hx]
    · simp [Measure.dirac_apply', hi, hx]
  have hIndicatorNonneg :
      0 ≤ ∑ i : Fin (n + 1),
        (({x} : Set E).indicator (fun _ ↦ (1 : ℝ))) (X 0 ((τ^[i]) ω)) := by
    refine Finset.sum_nonneg ?_
    intro i hi
    by_cases hx : X 0 ((τ^[i]) ω) = x
    · simp [hx]
    · simp [hx]
  have hENN :
      (((empiricalDistribution (Nat.succPNat n) (fun i ↦ X i) ω) {x} : NNReal) : ℝ≥0∞) =
        ENNReal.ofReal
          (birkhoffAverage ℝ τ
            (fun ω' ↦ ({x} : Set E).indicator (fun _ ↦ (1 : ℝ)) (X 0 ω'))
            (n + 1) ω) := by
  -- Proof comment: rewrite the empirical law as an averaged Dirac sum, then identify each Dirac
  -- singleton mass with the time-zero singleton indicator along the `τ`-orbit.
    calc
    (((empiricalDistribution (Nat.succPNat n) (fun i ↦ X i) ω) {x} : NNReal) : ℝ≥0∞) =
        ((n + 1 : ℕ) : ENNReal)⁻¹ * ∑ i : Fin (n + 1), (Measure.dirac (X i ω)) {x} := by
      rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, hEmpirical,
        Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
    _ = ENNReal.ofReal ((n + 1 : ℝ)⁻¹) *
          ∑ i : Fin (n + 1),
            ENNReal.ofReal
              ((({x} : Set E).indicator (fun _ ↦ (1 : ℝ))) (X 0 ((τ^[i]) ω))) := by
      simp_rw [hInv, hDirac]
    _ = ENNReal.ofReal
          (((n + 1 : ℝ)⁻¹) *
            ∑ i : Fin (n + 1),
              (({x} : Set E).indicator (fun _ ↦ (1 : ℝ))) (X 0 ((τ^[i]) ω))) := by
      rw [← ENNReal.ofReal_sum_of_nonneg]
      · rw [← ENNReal.ofReal_mul' hIndicatorNonneg]
      · intro i hi
        by_cases hx : X 0 ((τ^[i]) ω) = x
        · simp [hx]
        · simp [hx]
    _ = ENNReal.ofReal
          (birkhoffAverage ℝ τ
            (fun ω' ↦ ({x} : Set E).indicator (fun _ ↦ (1 : ℝ)) (X 0 ω'))
            (n + 1) ω) := by
      rw [birkhoffAverage, birkhoffSum, smul_eq_mul]
      congr 1
      rw [← Fin.sum_univ_eq_sum_range]
      norm_num
  simpa only [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    ENNReal.ofReal, ENNReal.toNNReal_coe] using congrArg ENNReal.toNNReal hENN

/-- For a Markov realization mixed with any initial probability measure `π`, the
time-zero event `{ω | X 0 ω = x}` has probability `π {x}` under `stationaryLaw P π`. -/
private lemma stationaryLaw_zeroCoordinateSingleton_eq_invariantMass
    (p : E → E → ℝ≥0∞)
    [IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X]
    {π : ProbabilityMeasure E} (x : E) :
    stationaryLaw P π (X 0 ⁻¹' ({x} : Set E)) = π {x} := by
  have hX0Meas : Measurable (X 0) :=
    (inferInstance : IsMarkovProcessRealization
      (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X).measurable_process 0
  have hInitial :
      ∀ y : E, (P y : Measure Ω) (X 0 ⁻¹' ({x} : Set E)) = (Measure.dirac y) {x} := by
    intro y
    simpa [Measure.map_apply hX0Meas (measurableSet_singleton x)] using
      congrArg (fun μ : Measure E ↦ μ ({x} : Set E))
        ((inferInstance : IsMarkovProcessRealization
          (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X).initial_eq y)
  have hA : MeasurableSet (X 0 ⁻¹' ({x} : Set E)) :=
    hX0Meas (measurableSet_singleton x)
  -- Proof comment: expand the stationary law as the weighted sum `∑ y, π{y} P_y`, then use the
  -- realization axiom at time `0` so the sum collapses to the Dirac singleton mass at `x`.
  rw [stationaryLaw_eq_sum, Measure.sum_apply _ hA]
  calc
    ∑' i : E, (((π : Measure E) ({i} : Set E)) • (P i : Measure Ω))
        (X 0 ⁻¹' ({x} : Set E)) =
        ∑' i : E, (((π : Measure E) ({i} : Set E)) • Measure.dirac i) ({x} : Set E) := by
      simp_rw [Measure.smul_apply, hInitial]
    _ =
        (Measure.sum fun i : E ↦ ((π : Measure E) ({i} : Set E)) • Measure.dirac i)
          ({x} : Set E) := by
      rw [Measure.sum_apply _ (measurableSet_singleton x)]
    _ = π {x} := by
      exact
        (Measure.sum_smul_dirac_singleton
          (f := fun y : E ↦ ((π : Measure E) ({y} : Set E))) (a := x)).trans
          (ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure π ({x} : Set E)).symm

/-- For a Markov realization mixed with any initial probability measure `π`, the
expectation of the time-zero singleton indicator under `stationaryLaw P π`, converted to
`NNReal`, equals `π {x}`. -/
private lemma stationaryLawExpectation_zeroIndicator_eq_invariantMass
    (p : E → E → ℝ≥0∞)
    [IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X]
    {π : ProbabilityMeasure E} (x : E) :
    Real.toNNReal
      (∫ ω, ({x} : Set E).indicator (fun _ ↦ (1 : ℝ)) (X 0 ω) ∂stationaryLaw P π) = π {x} := by
  let A : Set Ω := X 0 ⁻¹' ({x} : Set E)
  have hA : MeasurableSet A :=
    by
      simpa [A] using
        ((inferInstance : IsMarkovProcessRealization
          (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X).measurable_process 0)
          (measurableSet_singleton x)
  have hIndicator :
      (fun ω ↦ ({x} : Set E).indicator (fun _ ↦ (1 : ℝ)) (X 0 ω)) =
        A.indicator (fun _ ↦ (1 : ℝ)) := by
    funext ω
    by_cases hx : X 0 ω = x
    · simp [A, hx]
    · simp [A, hx]
  -- Proof comment: rewrite the observable as the event indicator of `{X 0 = x}`, convert its
  -- expectation to the set integral of `1`, and then evaluate that event under the stationary law.
  have hENN :
      ENNReal.ofReal
        (∫ ω, ({x} : Set E).indicator (fun _ ↦ (1 : ℝ)) (X 0 ω) ∂stationaryLaw P π) =
        (π {x} : ℝ≥0∞) := by
    calc
      ENNReal.ofReal
          (∫ ω, ({x} : Set E).indicator (fun _ ↦ (1 : ℝ)) (X 0 ω) ∂stationaryLaw P π) =
        ENNReal.ofReal (∫ ω, A.indicator (fun _ ↦ (1 : ℝ)) ω ∂stationaryLaw P π) := by
        simp [hIndicator]
      _ = ENNReal.ofReal (∫ ω in A, (1 : ℝ) ∂stationaryLaw P π) := by
        rw [integral_indicator hA]
      _ = stationaryLaw P π A := by
        rw [ofReal_setIntegral_one (stationaryLaw P π) A]
      _ = π {x} := by
        simpa [A] using stationaryLaw_zeroCoordinateSingleton_eq_invariantMass
          (P := P) (X := X) p (x := x) (π := π)
  simpa only [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    ENNReal.ofReal, ENNReal.toNNReal_coe] using congrArg ENNReal.toNNReal hENN

/-- For an irreducible countable discrete Markov realization with invariant probability
measure `π` and orbit identity `X n = X 0 ∘ τ^[n]`, the empirical occupation frequency of
`x` in the first `n + 1` observations converges almost surely under `stationaryLaw P π`
to the invariant singleton mass `π {x}`. -/
theorem occupationFrequency_tendsto_ae
    (hirr : IsIrreducibleMarkovChain P X)
    {π : ProbabilityMeasure E}
    (hπ : Kernel.Invariant (discreteMatrixKernel p) π.toMeasure)
    (hshift : ∀ n : ℕ, X n = X 0 ∘ τ^[n]) (x : E) :
    ∀ᵐ ω ∂stationaryLaw P π,
      Tendsto
        (fun n : ℕ ↦ (empiricalDistribution (Nat.succPNat n) (fun i ↦ X i) ω) {x})
        atTop
        (nhds (π {x})) := by
  let μ : Measure Ω := stationaryLaw P π
  let f : Ω → ℝ := fun ω ↦ ({x} : Set E).indicator (fun _ ↦ (1 : ℝ)) (X 0 ω)
  let T : Ω → ℕ → E := fun ω n ↦ X n ω
  let Q : Measure (ℕ → E) := stationaryProcessPathLaw (p := p) P X π
  let g : (ℕ → E) → ℝ := fun s ↦ ({x} : Set E).indicator (fun _ ↦ (1 : ℝ)) (s 0)
  have hT : Measurable T := measurable_pi_lambda _
    (inferInstance : IsMarkovProcessRealization
      (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X).measurable_process
  have hA : MeasurableSet ((fun s : ℕ → E ↦ s 0) ⁻¹' ({x} : Set E)) :=
    (measurableSet_singleton x).preimage
      (measurable_pi_apply 0 : Measurable (fun s : ℕ → E ↦ s 0))
  have hg_eq : g = ((fun s : ℕ → E ↦ s 0) ⁻¹' ({x} : Set E)).indicator
      (fun _ ↦ (1 : ℝ)) := by
    funext s
    by_cases hs : s 0 ∈ ({x} : Set E) <;> simp [g, Set.indicator, hs]
  have hg_integrable : Integrable g Q := by
    have : IsProbabilityMeasure Q := by dsimp [Q]; infer_instance
    rw [hg_eq]
    exact (integrable_const (1 : ℝ)).indicator hA
  have hPathAverage :
      ∀ᵐ s ∂Q, Tendsto (birkhoffAverage ℝ Stream'.tail g · s) atTop (nhds (Q[g])) :=
    birkhoffAverage_tendsto_ae_expectation_of_ergodic
      (τ := fun (s : ℕ → E) k ↦ Stream'.tail s k) (P := Q)
      (stationaryShift_ergodic hirr hπ) hg_integrable
  have hQ : Q = Measure.map T μ := stationaryProcessPathLaw_def (p := p) P X π
  have hPullback :
      ∀ᵐ ω ∂μ, Tendsto (birkhoffAverage ℝ Stream'.tail g · (T ω)) atTop (nhds (Q[g])) := by
    refine ae_of_ae_map (μ := μ) (p := fun s ↦
      Tendsto (birkhoffAverage ℝ Stream'.tail g · s) atTop (nhds (Q[g]))) hT.aemeasurable ?_
    rwa [← hQ]
  have hIntegral : Q[g] = μ[f] := by
    have hg : AEStronglyMeasurable g (Measure.map T μ) := by
      rw [← hQ]
      exact hg_integrable.aestronglyMeasurable
    calc
      Q[g] = (Measure.map T μ)[g] := congrArg (fun ν : Measure (ℕ → E) ↦ ν[g]) hQ
      _ = ∫ ω, g (T ω) ∂μ := integral_map hT.aemeasurable hg
      _ = μ[f] := rfl
  have hAverage (ω : Ω) (n : ℕ) :
      birkhoffAverage ℝ Stream'.tail g n (T ω) = birkhoffAverage ℝ τ f n ω := by
    unfold birkhoffAverage birkhoffSum
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcoordinate : ((Stream'.tail^[i]) (T ω)) 0 = X 0 (τ^[i] ω) :=
      (Stream'.get_eq_iterate_tail_zero (T ω) i).symm.trans (congrFun (hshift i) ω)
    simp only [g, f, hcoordinate]
  have hAverageAe :
      ∀ᵐ ω ∂μ, Tendsto (birkhoffAverage ℝ τ f · ω) atTop (nhds (μ[f])) := by
    filter_upwards [hPullback] with ω hω
    simpa only [hAverage, hIntegral] using hω
  have hAverageShiftAe :
      ∀ᵐ ω ∂μ, Tendsto (fun n ↦ birkhoffAverage ℝ τ f (n + 1) ω) atTop (nhds (μ[f])) := by
    filter_upwards [hAverageAe] with ω hω
    -- Proof comment: the empirical law uses the first `n + 1` coordinates, so shift the Birkhoff
    -- convergence along `n ↦ n + 1`.
    exact hω.comp (tendsto_add_atTop_nat 1)
  filter_upwards [hAverageShiftAe] with ω hω
  have hOfReal :
      Tendsto (fun n ↦ Real.toNNReal (birkhoffAverage ℝ τ f (n + 1) ω)) atTop
        (nhds (Real.toNNReal (μ[f]))) :=
    (continuous_real_toNNReal.tendsto _).comp hω
  have hEmpirical :
      (fun n : ℕ ↦ (empiricalDistribution (Nat.succPNat n) (fun i ↦ X i) ω) {x}) =
        fun n : ℕ ↦ Real.toNNReal (birkhoffAverage ℝ τ f (n + 1) ω) := by
    funext n
    simpa [f] using
      empiricalDistributionSingleton_eq_ofReal_birkhoffAverageZeroIndicator
        (X := X) (τ := τ) hshift x n ω
  have hExpectation : Real.toNNReal (μ[f]) = π {x} := by
    simpa [μ, f] using stationaryLawExpectation_zeroIndicator_eq_invariantMass
      (P := P) (X := X) p (x := x) (π := π)
  -- Proof comment: rewrite the pointwise empirical singleton masses via the Birkhoff bridge and
  -- identify the limiting expectation with the stationary singleton mass.
  have hOfReal' :
      Tendsto (fun n : ℕ ↦ (empiricalDistribution (Nat.succPNat n) (fun i ↦ X i) ω) {x}) atTop
        (nhds (Real.toNNReal (μ[f]))) := by
    refine hOfReal.congr' ?_
    exact Filter.Eventually.of_forall fun n => (congrFun hEmpirical n).symm
  simpa [hExpectation] using hOfReal'

end

end ProbabilityTheory

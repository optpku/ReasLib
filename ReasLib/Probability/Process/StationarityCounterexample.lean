/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.PMF.Uniform
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import ReasLib.Probability.Process.Stationary

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Equal marginals without stationarity

A process built from a uniformly distributed Boolean uses its negation at time
zero and the original Boolean at every positive time. All one-time marginals
are uniform. The pair at times one and two always agrees, while the pair at
times zero and one always differs, so shifting time changes the joint law.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 20.
-/

public section

open MeasureTheory

noncomputable section

namespace ProbabilityTheory.StationarityCounterexample

/-- The uniform Bernoulli probability law on `Bool`. -/
@[expose] def uniformBoolLaw : ProbabilityMeasure Bool :=
  ⟨(PMF.uniformOnFintype Bool).toMeasure, inferInstance⟩

-- Proof sketch: unfold `uniformBoolLaw`; it is defined to be the probability
-- measure associated with the uniform pmf on `Bool`.
/-- The underlying measure of the bundled Boolean law is the measure of the uniform PMF. -/
theorem uniformBoolLaw_eq :
    (uniformBoolLaw : Measure Bool) = (PMF.uniformOnFintype Bool).toMeasure := rfl

/-- The explicit counterexample process with `X₀(ω) = !ω` and `X_{n + 1}(ω) = ω`, so the tail is
constant while the initial coordinate is different. -/
@[expose] def flipFirstProcess : ℕ → Bool → Bool
  | 0, ω => !ω
  | _ + 1, ω => ω

-- Proof sketch: unfold `flipFirstProcess`; every positive-time coordinate is the
-- identity map on `Bool`.
/-- Every positive-time coordinate of the counterexample process is the identity map on `Bool`. -/
theorem flipFirstProcess_succ_apply (n : ℕ) (ω : Bool) :
    flipFirstProcess (n + 1) ω = ω := rfl

/-- The counterexample Bernoulli law is invariant under Boolean
negation. -/
private theorem uniformBoolLaw_map_not :
    Measure.map (fun ω : Bool ↦ !ω) (uniformBoolLaw : Measure Bool) =
      (uniformBoolLaw : Measure Bool) := by
  -- Proof comment: rewrite both measures as the uniform law on `Bool` and compare all measurable
  -- sets through the induced `PMF.map`.
  have hmap :
      Measure.map (fun ω : Bool ↦ !ω) ((PMF.uniformOnFintype Bool).toMeasure) =
        ((PMF.uniformOnFintype Bool).map (fun ω : Bool ↦ !ω)).toMeasure := by
    simpa using
      (PMF.toMeasure_map
        (p := PMF.uniformOnFintype Bool)
        (f := fun ω : Bool ↦ !ω)
        (hf := by fun_prop))
  rw [uniformBoolLaw_eq, hmap]
  congr
  ext b
  fin_cases b <;> simp [PMF.uniformOnFintype_apply]

/-- Stationarity of the path law forces equality in distribution of the
consecutive coordinate pairs `(X₁, X₂)` and `(X₀, X₁)` for the counterexample process. -/
private theorem pairIdentDistrib_of_stationary
    (hX :
      IsStationaryProcess
        flipFirstProcess
        (uniformBoolLaw : Measure Bool)) :
    IdentDistrib
      (fun ω ↦
        (flipFirstProcess 1 ω, flipFirstProcess 2 ω))
      (fun ω ↦
        (flipFirstProcess 0 ω, flipFirstProcess 1 ω))
      (uniformBoolLaw : Measure Bool)
      (uniformBoolLaw : Measure Bool) := by
  -- Proof comment: specialize stationarity to the shift `1` and read off the first two
  -- coordinates of the shifted and unshifted paths.
  let pairAtZeroOne : (ℕ → Bool) → Bool × Bool := fun x ↦ (x 0, x 1)
  have hpair :
      IdentDistrib
        (pairAtZeroOne ∘ fun ω t ↦ flipFirstProcess (1 + t) ω)
        (pairAtZeroOne ∘ fun ω t ↦ flipFirstProcess t ω)
        (uniformBoolLaw : Measure Bool)
        (uniformBoolLaw : Measure Bool) :=
    (hX 1).comp (by
      dsimp [pairAtZeroOne]
      fun_prop)
  -- Proof comment: unfold the pair projection after the shift.
  simpa [pairAtZeroOne, flipFirstProcess] using! hpair

-- Proof sketch: the measure `uniformBoolLaw` is symmetric under `ω ↦ !ω`, while
-- every positive-time coordinate of `flipFirstProcess` is the identity map; hence
-- each marginal has the same Bernoulli law.
/-- The Boolean process with
`X₁ = X₂ = X₃ = ...` still has the same one-dimensional marginal law at every time. -/
theorem identDistrib_flipFirstProcess (n : ℕ) :
    IdentDistrib
      (flipFirstProcess n)
      (flipFirstProcess 0)
      (uniformBoolLaw : Measure Bool)
      (uniformBoolLaw : Measure Bool) := by
  cases n with
  | zero =>
      -- Proof comment: time `0` is identically distributed with itself.
      simpa using!
        (IdentDistrib.refl
          (μ := (uniformBoolLaw : Measure Bool))
          (f := fun ω : Bool ↦ !ω)
          ((by fun_prop : Measurable (fun ω : Bool ↦ !ω)).aemeasurable))
  | succ n =>
      -- Proof comment: every positive-time coordinate is the identity, while time `0` is Boolean
      -- negation; the counterexample law is symmetric under this negation.
      refine
        { aemeasurable_fst := measurable_id.aemeasurable
          aemeasurable_snd := (by
            fun_prop : Measurable (fun ω : Bool ↦ !ω)).aemeasurable
          map_eq := ?_ }
      calc
        Measure.map (flipFirstProcess (n + 1))
            (uniformBoolLaw : Measure Bool)
            = Measure.map (fun ω : Bool ↦ ω) (uniformBoolLaw : Measure Bool) := by
              rfl
        _ = (uniformBoolLaw : Measure Bool) := by
              simp
        _ = Measure.map (fun ω : Bool ↦ !ω) (uniformBoolLaw : Measure Bool) := by
              rw [uniformBoolLaw_map_not]
        _ = Measure.map (flipFirstProcess 0)
              (uniformBoolLaw : Measure Bool) := by
              rfl

-- Proof sketch: under this process, the shifted pair `(X₁, X₂)` is almost surely concentrated on
-- the diagonal because all positive-time coordinates agree, while `(X₀, X₁)` is not; therefore the
-- whole process law cannot be shift-invariant.
/-- Under the uniform Boolean law, the process that flips the initial coordinate and
holds all positive-time coordinates constant fails stationarity. -/
theorem not_isStationaryProcess_flipFirstProcess :
    ¬ IsStationaryProcess
      flipFirstProcess
      (uniformBoolLaw : Measure Bool) := by
  intro hX
  let diagonal : Set (Bool × Bool) := {p | p.1 = p.2}
  have hdiag_meas : MeasurableSet diagonal := by
    -- Proof comment: every subset of the finite space `Bool × Bool` is measurable.
    classical
    exact (Set.toFinite diagonal).measurableSet
  have hpair_diag :
      ∀ᵐ ω ∂(uniformBoolLaw : Measure Bool),
        (flipFirstProcess 1 ω, flipFirstProcess 2 ω) ∈
          diagonal := by
    -- Proof comment: all positive-time coordinates coincide pointwise.
    filter_upwards [] with ω
    simp [diagonal, flipFirstProcess]
  have hpair_zero_one_diag :
      ∀ᵐ ω ∂(uniformBoolLaw : Measure Bool),
        (flipFirstProcess 0 ω, flipFirstProcess 1 ω) ∈
          diagonal :=
    (pairIdentDistrib_of_stationary hX).ae_snd hdiag_meas hpair_diag
  -- Proof comment: the pair `(X₀, X₁)` is always off the diagonal, contradicting the transferred
  -- almost-sure diagonal event.
  have hnot_diag :
      ¬ ∀ᵐ ω ∂(uniformBoolLaw : Measure Bool),
          (flipFirstProcess 0 ω, flipFirstProcess 1 ω) ∈
            diagonal := by
    simpa [diagonal, flipFirstProcess] using
      (show ¬ ∀ᵐ ω ∂(uniformBoolLaw : Measure Bool), False from by
        intro hzero
        have hzero' : (uniformBoolLaw : Measure Bool) = 0 := by
          simpa using hzero
        have huniv :
            (uniformBoolLaw : Measure Bool) Set.univ ≠ 0 := by
          have huniv' :
              (uniformBoolLaw : Measure Bool) Set.univ = 1 := by
            simpa using (measure_univ (μ := (uniformBoolLaw : Measure Bool)))
          rw [huniv']
          norm_num
        exact huniv (by simpa using congrArg (fun μ : Measure Bool ↦ μ Set.univ) hzero'))
  exact hnot_diag hpair_zero_one_diag

end ProbabilityTheory.StationarityCounterexample

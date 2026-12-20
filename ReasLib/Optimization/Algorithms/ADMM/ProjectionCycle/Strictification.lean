/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.CoordinateStrictification
public import ReasLib.Optimization.Algorithms.ADMM.ProjectionCyclePerturbation
public import ReasLib.Optimization.Algorithms.ADMM.ProjectionCycleCompression
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Making a projection cycle strict in both blocks

At relaxation `0 < γ < 2`, a projection cycle with at least two phases,
a nonzero phase residual, and one strict block admits a strict cycle at the
same relaxation. A small orthogonal auxiliary component makes the other
block strict while preserving the original strict inequalities.

The joint span of the two perturbed phase families gives Euclidean
coordinates of dimension at most twice the number of phases. The
construction preserves a nonzero phase residual and any common orthogonal
cyclic symmetry of the original data.
-/

public section

open Filter

namespace ConsensusADMM.IsProjectionCycle

open ConsensusADMM ProjectionCycle

universe u

variable {N : ℕ} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- With at least two phases and `0 < γ < 2`, a projection cycle with a nonzero
phase residual and at least one strict block yields a strict Euclidean cycle at
the same relaxation in dimension at most `2 * N`. Its residual is nonzero at
some phase, and it has orthogonal cyclic symmetry whenever the input cycle does. -/
theorem strictifyOneBlock (γ : ℝ) (η ν : ZMod N → E) (hN : 2 ≤ N)
    (hγ : 0 < γ) (hγtwo : γ < 2) (hcycle : ConsensusADMM.IsProjectionCycle γ η ν)
    (hnonzero : ∃ i, residual γ ν i ≠ 0) (hstrict : HasStrictBlock γ η ν) :
    ∃ d : ℕ, d ≤ 2 * N ∧
      ∃ eta' nu' : ZMod N → EuclideanSpace ℝ (Fin d),
        IsStrictProjectionCycle γ eta' nu' ∧
          (∃ i, residual γ nu' i ≠ 0) ∧
          (HasOrthogonalCyclicSymmetry η ν → HasOrthogonalCyclicSymmetry eta' nu') := by
  classical
  -- Local instance justification (proof-local temporary data): hN supplies NeZero N for the Fintype on ZMod N used by the cyclic Euclidean inner product, perturbation, and compression.
  letI : NeZero N := ⟨by omega⟩
  -- A sufficiently small positive scale preserves the original strict block.
  have positive_scale {P : ℝ → Prop} (h : ∀ᶠ ε in nhds (0 : ℝ), P ε) :
      ∃ ε : ℝ, ε ≠ 0 ∧ P ε := by
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp h
    refine ⟨δ / 2, ne_of_gt (by positivity), hball ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith
  -- The two auxiliary constructions fill the weak block. Their other supports
  -- are arbitrary, which is harmless after the common scale is made small.
  obtain ⟨η₁, ν₁, hsym₁, ε, hε, hpaired⟩ :
      ∃ η₁ ν₁ : ZMod N → EuclideanSpace ℝ (ZMod N),
        HasOrthogonalCyclicSymmetry η₁ ν₁ ∧ ∃ ε : ℝ, ε ≠ 0 ∧
          IsStrictProjectionCycle γ
            (fun i ↦ scaledPair ε (η i) (η₁ i))
            (fun i ↦ scaledPair ε (ν i) (ν₁ i)) := by
    rcases hstrict with hfirst | hsecond
    · let η₁ := auxiliarySecondEta (N := N) γ
      let ν₁ := auxiliaryNu (N := N) γ
      have hpreserve := strictSupports_scaledPair_eventually
        (xVertex γ η₁ ν₁) (firstNormal γ η₁ ν₁) hfirst
      obtain ⟨ε, hε, hεstrict⟩ := positive_scale hpreserve
      refine ⟨η₁, ν₁, auxiliary_second_symmetry γ, ε, hε, ?_⟩
      have hx := funext fun i ↦ (cycleVectors_scaledPair γ ε η ν η₁ ν₁ i).2.1
      have ha := funext fun i ↦ (cycleVectors_scaledPair γ ε η ν η₁ ν₁ i).2.2.1
      have hc := funext fun i ↦ (cycleVectors_scaledPair γ ε η ν η₁ ν₁ i).2.2.2
      constructor
      · rw [hx, ha]
        exact hεstrict
      · rw [hc]
        exact strictSupports_scaledPair hcycle.2 (auxiliary_second_strict hγ hγtwo) hε
    · let η₁ := auxiliaryFirstEta (N := N) γ
      let ν₁ := auxiliaryNu (N := N) γ
      have hpreserve := strictSupports_scaledPair_eventually η₁ (secondNormal γ ν₁) hsecond
      obtain ⟨ε, hε, hεstrict⟩ := positive_scale hpreserve
      refine ⟨η₁, ν₁, auxiliary_first_symmetry γ, ε, hε, ?_⟩
      have hx := funext fun i ↦ (cycleVectors_scaledPair γ ε η ν η₁ ν₁ i).2.1
      have ha := funext fun i ↦ (cycleVectors_scaledPair γ ε η ν η₁ ν₁ i).2.2.1
      have hc := funext fun i ↦ (cycleVectors_scaledPair γ ε η ν η₁ ν₁ i).2.2.2
      constructor
      · rw [hx, ha]
        exact strictSupports_scaledPair hcycle.1 (auxiliary_first_strict hγ) hε
      · rw [hc]
        exact hεstrict
  -- Restrict the paired data to their joint span and choose orthonormal
  -- coordinates. This also transports a phase map whenever one was supplied.
  obtain ⟨d, hd, η', ν', hstrict', hnonzero', hsym'⟩ :=
    ConsensusADMM.IsStrictProjectionCycle.compress γ (fun i ↦ scaledPair ε (η i) (η₁ i))
      (fun i ↦ scaledPair ε (ν i) (ν₁ i)) hpaired
      (residual_scaledPair_nonzero γ ε ν ν₁ hnonzero)
  exact ⟨d, hd, η', ν', hstrict', hnonzero',
    fun hsym ↦ hsym' (symmetry_scaledPair ε hsym hsym₁)⟩

end ConsensusADMM.IsProjectionCycle

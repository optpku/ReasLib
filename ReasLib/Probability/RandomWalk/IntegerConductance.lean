/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.RandomWalk.IntegerEnvironment
public import ReasLib.Probability.RandomWalk.ConductanceTransition

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Geometric conductances for biased walks on the integers

The edge from `x` to `x + 1` has conductance `(p / (1 - p)) ^ x`, with the
same weight in both directions. For `0 < p < 1`, normalizing by the total
conductance at each vertex gives the nearest-neighbor walk with right-jump
probability `p`. The module proves irreducibility and evaluates the geometric
series of resistances along the nonnegative half-line for `p > 1 / 2`.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 19.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal ProbabilityTheory unitInterval

noncomputable section

universe u

namespace ProbabilityTheory.IntegerWalk

variable {Ω : Type u} [MeasurableSpace Ω]

/-- The edge between `x` and `x + 1` has conductance `(p / (1 - p)) ^ x`.
Nonadjacent pairs have zero conductance. -/
@[expose] def geometricConductance (p : I) : ℤ → ℤ → ℝ≥0∞ :=
  fun x y ↦
    if y = x + 1 then
      ENNReal.ofReal (((p : ℝ) / (1 - (p : ℝ))) ^ x)
    else if y = x - 1 then
      ENNReal.ofReal (((p : ℝ) / (1 - (p : ℝ))) ^ y)
    else
      0

/-- The geometric conductance between adjacent integers is the power of `p / (1 - p)`
at the smaller endpoint. It vanishes on nonadjacent pairs. -/
theorem geometricConductance_apply (p : I) (x y : ℤ) :
    geometricConductance p x y =
      if y = x + 1 then
        ENNReal.ofReal (((p : ℝ) / (1 - (p : ℝ))) ^ x)
      else if y = x - 1 then
        ENNReal.ofReal (((p : ℝ) / (1 - (p : ℝ))) ^ y)
      else
        0 := by
  -- Proof comment: this is exactly the defining `if`-expression.
  rfl

/-- For `0 < p < 1` and `q = p / (1 - p)`, the real weights `q ^ x` and
`q ^ (x - 1)` on the two edges incident to `x` sum to `q ^ (x - 1) / (1 - p)`. -/
theorem geometricRowSum
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (x : ℤ) :
    let q : ℝ := (p : ℝ) / (1 - (p : ℝ))
    q ^ x + q ^ (x - 1) = q ^ (x - 1) / (1 - (p : ℝ)) := by
  set q : ℝ := (p : ℝ) / (1 - (p : ℝ))
  have hq_pos : 0 < q := by
    dsimp [q]
    exact div_pos hp0 (sub_pos.mpr hp1)
  have hq_ne : q ≠ 0 := ne_of_gt hq_pos
  have hstep : q ^ x = q ^ (x - 1) * q := by
    have hx : x = (x - 1) + 1 := by
      omega
    rw [hx, zpow_add₀ hq_ne]
    simp
  have hsub : 1 - (p : ℝ) ≠ 0 := by
    linarith
  -- Proof comment: factor out the common power `q ^ (x - 1)` and simplify `q + 1`.
  calc
    q ^ x + q ^ (x - 1) = q ^ (x - 1) * q + q ^ (x - 1) := by
      rw [hstep]
    _ = q ^ (x - 1) * (q + 1) := by
      ring
    _ = q ^ (x - 1) / (1 - (p : ℝ)) := by
      dsimp [q]
      field_simp [hsub]
      ring

/-- For `0 < p < 1`, the total geometric conductance at `x` is
`(p / (1 - p)) ^ (x - 1) / (1 - p)`. -/
theorem conductance_geometricConductance
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (x : ℤ) :
    conductance (geometricConductance p) x =
      ENNReal.ofReal ((((p : ℝ) / (1 - (p : ℝ))) ^ (x - 1)) / (1 - (p : ℝ))) := by
  classical
  -- Proof comment: only the two neighbors `x ± 1` contribute to the row sum.
  have hsupport :
      ∀ y ∉ ({x + 1, x - 1} : Finset ℤ), geometricConductance p x y = 0 := by
    intro y hy
    have hy_right : y ≠ x + 1 := by
      intro hy'
      exact hy (by simp [hy'])
    have hy_left : y ≠ x - 1 := by
      intro hy'
      exact hy (by simp [hy'])
    simp [geometricConductance, hy_right, hy_left]
  rw [conductance, tsum_eq_sum hsupport]
  have hneq : x + 1 ≠ x - 1 := by
    omega
  have hneq' : x - 1 ≠ x + 1 := by
    omega
  simp [geometricConductance, hneq, hneq']
  set q : ℝ := (p : ℝ) / (1 - (p : ℝ))
  have hq_pos : 0 < q := by
    dsimp [q]
    exact div_pos hp0 (sub_pos.mpr hp1)
  have hq_nonneg : 0 ≤ q := hq_pos.le
  rw [← ENNReal.ofReal_add (zpow_nonneg hq_nonneg _) (zpow_nonneg hq_nonneg _)]
  -- Proof comment: the remaining real identity is the normalized two-edge formula.
  congr 1
  simpa [q] using geometricRowSum p hp0 hp1 x

/-- For `0 < p < 1`, the row-normalized geometric conductances give the singleton
transition masses of the biased nearest-neighbor walk. -/
theorem geometricConductance_transitionMatrix
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    conductanceTransitionMatrix (geometricConductance p) =
      fun x y ↦
        Kernel.translate (stepPMF p).toMeasure x {y} := by
  ext x y
  set q : ℝ := (p : ℝ) / (1 - (p : ℝ))
  have hq_pos : 0 < q := by
    dsimp [q]
    exact div_pos hp0 (sub_pos.mpr hp1)
  have hq_ne : q ≠ 0 := ne_of_gt hq_pos
  have hsub_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  have hsub_ne : 1 - (p : ℝ) ≠ 0 := ne_of_gt hsub_pos
  have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt hp0
  have hrow_pos : 0 < q ^ (x - 1) / (1 - (p : ℝ)) := by
    exact div_pos (zpow_pos hq_pos _) hsub_pos
  rw [conductanceTransitionMatrix_apply]
  rw [conductance_geometricConductance p hp0 hp1 x]
  rw [stepKernel_apply_singleton p x y]
  by_cases hy1 : y = x + 1
  · subst y
    have hpow : q ^ x = q ^ (x - 1) * q := by
      have hx : x = (x - 1) + 1 := by
        omega
      rw [hx, zpow_add₀ hq_ne]
      simp
    -- Proof comment: on the right-jump branch, the normalized conductance is exactly `p`.
    simp [geometricConductance]
    rw [← ENNReal.ofReal_div_of_pos hrow_pos]
    congr 1
    rw [hpow]
    dsimp [q]
    field_simp [hsub_ne, hp_ne]
  · by_cases hy_left : y = x - 1
    · subst y
      have hbranch : x - 1 ≠ x + 1 := by
        omega
      -- Proof comment: on the left-jump branch, the same normalization yields `1 - p`.
      simp [geometricConductance, hbranch]
      rw [← ENNReal.ofReal_div_of_pos hrow_pos]
      congr 1
      have hqpow_ne : q ^ (x - 1) ≠ 0 := zpow_ne_zero _ hq_ne
      dsimp [q]
      field_simp [hqpow_ne, hsub_ne]
    · simp [geometricConductance, hy1, hy_left]

/-- The geometric conductance of an edge is invariant under swapping its endpoints. -/
theorem geometricConductance_symmetric (p : I) (x y : ℤ) :
    geometricConductance p x y =
      geometricConductance p y x := by
  -- Proof comment: both orientations of a nearest-neighbor edge carry the same weight.
  by_cases hy1 : y = x + 1
  · subst y
    simp [geometricConductance, add_assoc]
  · by_cases hy_left : y = x - 1
    · subst y
      simp [geometricConductance, sub_eq_add_neg]
    · have hx_right : x ≠ y + 1 := by
        omega
      have hx_left : x ≠ y - 1 := by
        omega
      simp [geometricConductance, hy1, hy_left, hx_right, hx_left]

/-- For `0 < p < 1`, the total geometric conductance at the origin is `1 / p`. -/
theorem geometricConductance_zero
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    conductance (geometricConductance p) 0 =
      ENNReal.ofReal ((p : ℝ)⁻¹) := by
  have hsub_ne : 1 - (p : ℝ) ≠ 0 := by
    linarith
  have hp_ne : (p : ℝ) ≠ 0 := by
    linarith
  -- Proof comment: the explicit row-sum formula at `x = 0` collapses to the reciprocal `1 / p`.
  rw [conductance_geometricConductance p hp0 hp1 0]
  simp
  congr 1
  field_simp [hsub_ne, hp_ne]

/-- At bias one, the total geometric conductance at the origin is one. -/
theorem geometricConductance_zero_one :
    conductance (geometricConductance (1 : I)) 0 = 1 := by
  classical
  -- Proof comment: only the neighbors `1` and `-1` contribute to the row sum at `0`.
  have hsupport :
      ∀ y ∉ ({(1 : ℤ), (-1 : ℤ)} : Finset ℤ),
        geometricConductance (1 : I) 0 y = 0 := by
    intro y hy
    have hy_right : y ≠ 1 := by
      intro hy'
      exact hy (by simp [hy'])
    have hy_left : y ≠ -1 := by
      intro hy'
      exact hy (by simp [hy'])
    simp [geometricConductance, hy_right, hy_left]
  rw [conductance, tsum_eq_sum hsupport]
  have hneq : (1 : ℤ) ≠ -1 := by
    norm_num
  simp [geometricConductance, hneq]

/-- For `0 < p < 1`, the normalized geometric conductance matrix is a random walk
with those geometric edge weights. -/
theorem geometricConductance_isRandomWalkWithWeights
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    IsRandomWalkWithWeights
      (conductanceTransitionMatrix (geometricConductance p))
      (geometricConductance p) := by
  refine conductanceTransitionMatrix_isRandomWalkWithWeights ?_ ?_ ?_
  · intro x y
    exact geometricConductance_symmetric p x y
  · intro x
    rw [conductance_geometricConductance p hp0 hp1 x]
    simp
  · intro x
    rw [conductance_geometricConductance p hp0 hp1 x]
    exact ENNReal.ofReal_pos.mpr <|
      div_pos (zpow_pos (div_pos hp0 (sub_pos.mpr hp1)) _) (sub_pos.mpr hp1)

private theorem geometricConductance_matrixKernel_eq
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    discreteMatrixKernel (conductanceTransitionMatrix (geometricConductance p)) =
      Kernel.translate (stepPMF p).toMeasure := by
  rw [geometricConductance_transitionMatrix p hp0 hp1]
  exact discreteMatrixKernel_singletonMass _

/-- For `0 < p < 1`, a realization of the biased translation-kernel powers also
realizes the geometric conductance-kernel powers for the same starting measures and process. -/
theorem geometricConductance_realization
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (P : ℤ → ProbabilityMeasure Ω) (X : ℕ → Ω → ℤ)
    [IsMarkovProcessRealization
      (fun n : ℕ ↦ Kernel.translate (stepPMF p).toMeasure ^ n)
      P X] :
    IsMarkovProcessRealization
      (fun n : ℕ ↦
        discreteMatrixKernel
          (conductanceTransitionMatrix (geometricConductance p)) ^ n)
      P X := by
  rw [geometricConductance_matrixKernel_eq p hp0 hp1]
  infer_instance

/-- For `p > 1 / 2`, the real geometric resistance series with ratio `(1 - p) / p`
is summable. -/
theorem summable_geometricResistanceSeries
    (p : I) (hp : 1 / 2 < (p : ℝ)) :
    Summable (fun n : ℕ ↦ ((1 - (p : ℝ)) / (p : ℝ)) ^ n) := by
  have hp0 : 0 < (p : ℝ) := by
    linarith
  have hq_nonneg : 0 ≤ (1 - (p : ℝ)) / (p : ℝ) := by
    exact div_nonneg (sub_nonneg.mpr p.2.2) hp0.le
  have hq_lt_one : (1 - (p : ℝ)) / (p : ℝ) < 1 := by
    have := hp
    field_simp [hp0.ne']
    linarith
  -- Proof comment: the resistance terms form a geometric series with ratio in `[0, 1)`.
  exact summable_geometric_of_lt_one hq_nonneg hq_lt_one

/-- For `p > 1 / 2`, the real geometric resistance series with ratio `(1 - p) / p`
and initial term one sums to `p / (2 * p - 1)`. -/
theorem geometricResistanceSeries_eq
    (p : I) (hp : 1 / 2 < (p : ℝ)) :
    ∑' n : ℕ, ((1 - (p : ℝ)) / (p : ℝ)) ^ n = (p : ℝ) / (2 * (p : ℝ) - 1) := by
  have hp0 : 0 < (p : ℝ) := by
    linarith
  have hq_nonneg : 0 ≤ (1 - (p : ℝ)) / (p : ℝ) := by
    exact div_nonneg (sub_nonneg.mpr p.2.2) hp0.le
  have hq_lt_one : (1 - (p : ℝ)) / (p : ℝ) < 1 := by
    field_simp [hp0.ne']
    linarith
  have hgeom :
      ∑' n : ℕ, ((1 - (p : ℝ)) / (p : ℝ)) ^ n =
        1 / (1 - ((1 - (p : ℝ)) / (p : ℝ))) := by
    simpa [one_div] using tsum_geometric_of_lt_one hq_nonneg hq_lt_one
  rw [hgeom]
  field_simp [hp0.ne']
  ring

/-- For `0 < p < 1`, the normalized geometric conductance kernel on the integers
is irreducible for counting measure. -/
theorem geometricConductanceKernel_isIrreducible
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    Kernel.IsIrreducible (Measure.count : Measure ℤ)
      (discreteMatrixKernel
        (conductanceTransitionMatrix (geometricConductance p))) := by
  rw [geometricConductance_matrixKernel_eq p hp0 hp1,
    ← discreteMatrixKernel_singletonMass (Kernel.translate (stepPMF p).toMeasure)]
  exact stepMatrixKernel_isIrreducible p hp0 hp1

end ProbabilityTheory.IntegerWalk

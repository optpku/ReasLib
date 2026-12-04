/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Topology.UnitInterval
public import ReasLib.Probability.Kernel.Translation
public import ReasLib.Probability.RandomWalk.ConductanceTransition

import Mathlib.Tactic.NormNum

/-!
# Nearest-neighbor random walks on the integers

The step law jumps right with probability `p` and left with probability `1 - p`.
The translated step kernel has these masses at the two neighbors. At bias one,
its `n`-step row from `x` is the point mass at `x + n`.

For the symmetric walk, normalizing unit conductances on consecutive integers
gives the same transition probabilities. The series and parallel resistance
expression for the two unit-resistance rays from the origin is infinite.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 19.
-/

public section

open scoped ENNReal unitInterval
open unitInterval

noncomputable section

namespace ProbabilityTheory.IntegerWalk

/-- The symmetric bias `1 / 2` lies in the real unit interval. -/
theorem halfBias_mem : 0 ≤ (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) ≤ 1 := by
  constructor <;> norm_num

/-- The unit-interval parameter for a nearest-neighbor walk with equal jump probabilities. -/
@[expose] def halfBias : I :=
  ⟨(1 / 2 : ℝ), halfBias_mem⟩

theorem stepBernoulliMass (p : I) (b : Bool) :
    ProbabilityTheory.bernoulliMeasure (1 : ℤ) (-1) p {if b then 1 else -1} =
      ↑(bif b then toNNReal p else 1 - toNNReal p) := by
  classical
  cases b with
  | false =>
    change ProbabilityTheory.bernoulliMeasure (1 : ℤ) (-1) p {-1} =
      ↑(1 - toNNReal p)
    have h : (1 : ℤ) ∉ ({-1} : Set ℤ) := by norm_num [Set.mem_singleton_iff]
    rw [ProbabilityTheory.bernoulliMeasure_apply p (measurableSet_singleton (-1 : ℤ)),
      ite_eq_right h, ite_eq_left (Set.mem_singleton (-1 : ℤ))]
    have hp : toNNReal p ≤ (1 : NNReal) := NNReal.coe_le_coe.mp p.2.2
    exact congrArg (fun x : NNReal ↦ (x : ℝ≥0∞))
      (NNReal.eq (NNReal.coe_sub hp).symm)
  | true =>
    change ProbabilityTheory.bernoulliMeasure (1 : ℤ) (-1) p {1} = ↑(toNNReal p)
    have h : (-1 : ℤ) ∉ ({1} : Set ℤ) := by norm_num [Set.mem_singleton_iff]
    rw [ProbabilityTheory.bernoulliMeasure_apply p (measurableSet_singleton (1 : ℤ)),
      ite_eq_left (Set.mem_singleton (1 : ℤ)), ite_eq_right h]

/-- The nearest-neighbor increment law on the integers, with jumps to `1` and `-1` with
probabilities `p` and `1 - p`, respectively. -/
@[expose] def stepPMF (p : I) : PMF ℤ := by
  refine (PMF.ofFintype (fun b : Bool ↦
    ProbabilityTheory.bernoulliMeasure (1 : ℤ) (-1) p {if b then 1 else -1}) ?_).map
    fun b ↦ if b then (1 : ℤ) else -1
  have hp : toNNReal p ≤ (1 : NNReal) := NNReal.coe_le_coe.mp p.2.2
  have hpos : ProbabilityTheory.bernoulliMeasure (1 : ℤ) (-1) p {1} =
      (↑(toNNReal p) : ℝ≥0∞) := stepBernoulliMass p true
  have hneg : ProbabilityTheory.bernoulliMeasure (1 : ℤ) (-1) p {-1} =
      (↑(1 - toNNReal p) : ℝ≥0∞) := stepBernoulliMass p false
  rw [Fintype.sum_bool]
  change ProbabilityTheory.bernoulliMeasure (1 : ℤ) (-1) p {1} +
    ProbabilityTheory.bernoulliMeasure (1 : ℤ) (-1) p {-1} = 1
  rw [hpos, hneg, ← ENNReal.coe_add, add_comm (toNNReal p), tsub_add_cancel_of_le hp,
    ENNReal.coe_one]

/-- Unit conductances on adjacent integers and zero conductances on all other pairs. -/
@[expose] def unitConductance : ℤ → ℤ → ℝ≥0∞ :=
  fun x y ↦ if |x - y| = 1 then 1 else 0

/-- The series/parallel resistance expression for two rays of unit resistances in parallel. -/
@[expose] def unitResistanceSeries : ℝ≥0∞ :=
  (1 / (2 : ℝ≥0∞)) * ∑' _ : ℕ, (1 : ℝ≥0∞)

/-- The series/parallel expression is infinite because the sum of unit edge resistances
along either ray diverges. -/
theorem unitResistanceSeries_eq_top : unitResistanceSeries = ∞ := by
  rw [unitResistanceSeries, ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero]
  simp

private theorem unitConductance_rowSum (x : ℤ) : conductance unitConductance x = 2 := by
  classical
  rw [conductance, tsum_eq_sum (s := {x - 1, x + 1})]
  · have h : x - 1 ≠ x + 1 := by omega
    have h₁ : |x - (x - 1)| = 1 := by rw [show x - (x - 1) = 1 by omega, abs_one]
    have h₂ : |x - (x + 1)| = 1 := by rw [show x - (x + 1) = -1 by omega, abs_neg, abs_one]
    rw [Finset.sum_pair h]
    simp only [unitConductance, h₁, h₂, ite_true, one_add_one_eq_two]
  · intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    rw [unitConductance, ite_eq_right]
    rw [abs_eq (by decide : (0 : ℤ) ≤ 1)]
    omega

/-- Normalizing the unit conductances on the integers gives the singleton transition
probabilities of the translation kernel with fair nearest-neighbor increments. -/
theorem conductanceTransitionMatrix_eq (x y : ℤ) :
    conductanceTransitionMatrix unitConductance x y =
      Kernel.translate (stepPMF halfBias).toMeasure x {y} := by
  rw [conductanceTransitionMatrix_apply, unitConductance_rowSum, Kernel.translate_apply_singleton,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), stepPMF, PMF.map_apply,
    tsum_fintype, Fintype.sum_bool]
  simp only [PMF.ofFintype_apply, Bool.false_eq_true, ite_false, ite_true, Bool.cond_false,
    Bool.cond_true]
  have hpos : ProbabilityTheory.bernoulliMeasure (1 : ℤ) (-1) halfBias {1} =
      (↑(toNNReal halfBias) : ℝ≥0∞) := stepBernoulliMass halfBias true
  have hneg : ProbabilityTheory.bernoulliMeasure (1 : ℤ) (-1) halfBias {-1} =
      (↑(1 - toNNReal halfBias) : ℝ≥0∞) := stepBernoulliMass halfBias false
  rw [hpos, hneg]
  have hp : toNNReal halfBias = (1 : NNReal) / 2 := by
    apply NNReal.eq
    change (1 : ℝ) / 2 = _
    norm_num
  have hq : 1 - toNNReal halfBias = toNNReal halfBias := by
    rw [hp]
    apply tsub_eq_of_eq_add
    apply NNReal.eq
    norm_num
  have hc : (↑(toNNReal halfBias) : ℝ≥0∞) = 1 / 2 := by
    rw [hp, ENNReal.coe_div (by norm_num)]
    norm_num
  rw [hq, hc]
  have habs : |x - y| = 1 ↔ y - x = 1 ∨ y - x = -1 := by
    rw [abs_eq (by decide : (0 : ℤ) ≤ 1)]
    omega
  simp only [unitConductance, habs]
  by_cases h₁ : y - x = 1 <;> by_cases h₂ : y - x = -1
  · omega
  all_goals simp [h₁, h₂]

end ProbabilityTheory.IntegerWalk

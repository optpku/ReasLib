module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Topology.UnitInterval
public import ReasLib.Probability.Kernel.Translation
public import ReasLib.Probability.RandomWalk.ConductanceTransition

import Mathlib.Tactic.NormNum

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

/-- The nearest-neighbor increment law on the integers, with jumps to `1` and `-1` with
probabilities `p` and `1 - p`, respectively. -/
@[expose] def stepPMF (p : I) : PMF ℤ :=
  (PMF.bernoulli (toNNReal p) (NNReal.coe_le_coe.mp p.2.2)).map fun b ↦ if b then (1 : ℤ) else -1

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
    simp only [unitConductance, h₁, h₂, if_true, one_add_one_eq_two]
  · intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    rw [unitConductance, if_neg]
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
  simp only [Bool.false_eq_true, if_false, if_true, PMF.bernoulli_apply, Bool.cond_false,
    Bool.cond_true]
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

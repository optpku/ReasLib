/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.RandomWalk.Integer
public import ReasLib.Probability.RandomWalk.Environment

import ReasLib.Probability.Kernel.Period
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The constant-bias environment on the integers

A constant right-jump probability `p` gives an environment whose transition matrix
agrees with the translated nearest-neighbor step law. For `0 < p < 1`, the environment
is elliptic and the kernel is irreducible by monotone paths between integer sites.

The rightward Solomon series has geometric terms with ratio `(1 - p) / p` and
is finite when `p > 1 / 2`.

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

/-- The nearest-neighbor environment with right-jump probability `p` at every integer site. -/
@[expose] def environment (p : I) : RandomEnvironment where
  rightJumpProb := fun _ ↦ unitInterval.toNNReal p
  rightJumpProb_le_one := fun _ ↦ by
    simpa [unitInterval.toNNReal] using! p.2.2

/-- The constant-bias environment is elliptic when `0 < p < 1`. -/
theorem environment_isElliptic
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    (environment p).IsElliptic := by
  intro x
  change 0 < unitInterval.toNNReal p ∧ unitInterval.toNNReal p < 1
  exact ⟨NNReal.coe_lt_coe.mp hp0, NNReal.coe_lt_coe.mp hp1⟩

/-- The constant-bias transition matrix consists of the singleton masses of the
nearest-neighbor translation kernel. -/
theorem environment_transitionMatrix
    (p : I) (x y : ℤ) :
    randomEnvironmentTransitionMatrix (environment p) x y =
      Kernel.translate (stepPMF p).toMeasure x {y} := by
  have hright : ((environment p).rightJumpProb x : ℝ≥0∞) = ENNReal.ofReal (p : ℝ) := by
    simpa [environment, unitInterval.toNNReal] using!
      (ENNReal.ofReal_eq_coe_nnreal p.2.1).symm
  have hleft :
      (((1 : ℝ≥0) - (environment p).rightJumpProb x : ℝ≥0) : ℝ≥0∞) =
        ENNReal.ofReal (1 - (p : ℝ)) := by
    rw [ENNReal.coe_sub, ENNReal.coe_one, hright, ENNReal.ofReal_sub 1 p.2.1,
      ENNReal.ofReal_one]
  rw [randomEnvironmentTransitionMatrix_apply, stepKernel_apply_singleton, hright, hleft]

private theorem environment_matrixKernel_eq (p : I) :
    discreteMatrixKernel (randomEnvironmentTransitionMatrix (environment p)) =
      Kernel.translate (stepPMF p).toMeasure := by
  have hmatrix := funext fun x ↦ funext fun y ↦ environment_transitionMatrix p x y
  rw [hmatrix]
  exact discreteMatrixKernel_singletonMass _

/-- A realization of the biased translation-kernel powers also realizes the powers of
the constant-environment matrix kernel, with the same starting measures and process. -/
theorem environment_realization
    (p : I) (P : ℤ → ProbabilityMeasure Ω) (X : ℕ → Ω → ℤ)
    [IsMarkovProcessRealization
      (fun n : ℕ ↦ Kernel.translate (stepPMF p).toMeasure ^ n)
      P X] :
    IsMarkovProcessRealization
      (fun n : ℕ ↦
        discreteMatrixKernel (randomEnvironmentTransitionMatrix (environment p)) ^ n)
      P X := by
  rw [environment_matrixKernel_eq]
  infer_instance

/-- At positive bias `p`, the Solomon ratio of the constant environment equals
`(1 - p) / p` at every site. -/
theorem environment_ratio
    (p : I) (hp0 : 0 < (p : ℝ)) (x : ℤ) :
    ρ[environment p](x) =
      ENNReal.ofReal ((1 - (p : ℝ)) / (p : ℝ)) := by
  have hp_nonneg : 0 ≤ (p : ℝ) := hp0.le
  have hp_le_one : (p : ℝ) ≤ 1 := p.2.2
  have hnum :
      (1 : ℝ≥0∞) - (environment p).rightJumpProb x =
        ENNReal.ofReal (1 - (p : ℝ)) := by
    have hden :
        ((environment p).rightJumpProb x : ℝ≥0∞) =
          ENNReal.ofReal (p : ℝ) := by
      simpa [environment, unitInterval.toNNReal] using!
        (ENNReal.ofReal_eq_coe_nnreal hp_nonneg).symm
    calc
      (1 : ℝ≥0∞) - (environment p).rightJumpProb x
          = 1 - ENNReal.ofReal (p : ℝ) := by
              rw [hden]
      _ = ENNReal.ofReal (1 - (p : ℝ)) := by
            symm
            simpa using (ENNReal.ofReal_sub 1 hp_nonneg)
  have hden :
      ((environment p).rightJumpProb x : ℝ≥0∞) =
        ENNReal.ofReal (p : ℝ) := by
    simpa [environment, unitInterval.toNNReal] using!
      (ENNReal.ofReal_eq_coe_nnreal hp_nonneg).symm
  rw [randomEnvironmentRatio, hnum, hden, ← ENNReal.ofReal_div_of_pos hp0]

/-- At positive bias `p`, the rightward Solomon product indexed by `n` is
`((1 - p) / p) ^ (n + 1)`. -/
theorem environment_rightSeriesTerm
    (p : I) (hp0 : 0 < (p : ℝ)) :
    ∀ n : ℕ,
      randomEnvironmentRightSeriesTerm (environment p) n =
        ENNReal.ofReal (((1 - (p : ℝ)) / (p : ℝ)) ^ (n + 1))
  | 0 => by
      simp [randomEnvironmentRightSeriesTerm, environment_ratio p hp0 0]
  | n + 1 => by
      have hratio_nonneg : 0 ≤ ((1 - (p : ℝ)) / (p : ℝ)) := by
        exact div_nonneg (sub_nonneg.mpr p.2.2) hp0.le
      rw [randomEnvironmentRightSeriesTerm_succ,
        environment_rightSeriesTerm p hp0 n,
        environment_ratio p hp0 (n + 1)]
      rw [← ENNReal.ofReal_mul]
      · simp [pow_succ', mul_comm]
      · exact pow_nonneg hratio_nonneg _

/-- The rightward Solomon series of the constant environment is finite when `p > 1 / 2`. -/
theorem environment_rightSeries_lt_top
    (p : I) (hp : 1 / 2 < (p : ℝ)) :
    R⁺[environment p] < ∞ := by
  let r : ℝ := (1 - (p : ℝ)) / (p : ℝ)
  have hp0 : 0 < (p : ℝ) := by
    linarith
  have hr_nonneg : 0 ≤ r := by
    dsimp [r]
    exact div_nonneg (sub_nonneg.mpr p.2.2) hp0.le
  have hr_lt_one : r < 1 := by
    dsimp [r]
    field_simp [hp0.ne']
    linarith
  have hr_enn_lt_one : ENNReal.ofReal r < 1 := by
    rwa [ENNReal.ofReal_lt_one]
  calc
    R⁺[environment p]
        = ∑' n : ℕ, ENNReal.ofReal (r ^ (n + 1)) := by
            rw [randomEnvironmentRightSeries_def]
            refine tsum_congr fun n ↦ ?_
            simpa [r] using
              environment_rightSeriesTerm p hp0 n
    _ = ∑' n : ℕ, (ENNReal.ofReal r) ^ (n + 1) := by
          refine tsum_congr fun n ↦ ?_
          simpa using (ENNReal.ofReal_pow hr_nonneg (n + 1))
    _ = ENNReal.ofReal r * (1 - ENNReal.ofReal r)⁻¹ := by
          simpa using ENNReal.tsum_geometric_add_one (ENNReal.ofReal r)
    _ < ∞ := by
      have hgeom_lt_top : (1 - ENNReal.ofReal r)⁻¹ < ∞ := by
        simpa using (tsum_geometric_lt_top (r := ENNReal.ofReal r)).2 hr_enn_lt_one
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hgeom_lt_top

/-- A positive `n`-step matrix-kernel transition followed by a positive one-step
transition gives positive `(n + 1)`-step mass. -/
private theorem matrixKernel_singleton_pos_succ
    {p : ℤ → ℤ → ℝ≥0∞} {x y z : ℤ} {n : ℕ}
    (hxy : 0 < ((discreteMatrixKernel p ^ n) x) ({y} : Set ℤ))
    (hyz : 0 < (discreteMatrixKernel p) y ({z} : Set ℤ)) :
    0 < ((discreteMatrixKernel p ^ (n + 1)) x) ({z} : Set ℤ) := by
  rw [← mem_positiveTransitionStepSet_iff] at hxy ⊢
  have hyz' : 1 ∈ positiveTransitionStepSet (discreteMatrixKernel p) y z := by
    simpa only [mem_positiveTransitionStepSet_iff, pow_one] using hyz
  exact positiveTransitionStepSet_add_mem hxy hyz'

/-- When `p > 0`, the monotone right path from `x` to `x + n` gives positive
`n`-step mass. -/
private theorem rightPathMass_pos
    (p : I) (hp0 : 0 < (p : ℝ)) (x : ℤ) :
    ∀ n : ℕ,
      0 <
        ((discreteMatrixKernel (fun a b ↦
            Kernel.translate (stepPMF p).toMeasure a {b}) ^ n) x)
          ({x + n} : Set ℤ) := by
  intro n
  induction n generalizing x with
  | zero =>
      -- Proof comment: the zero-step kernel is the identity, so it charges the starting point.
      rw [pow_zero]
      simpa using!
        (show 0 < (Kernel.id x) ({x} : Set ℤ) by
          rw [Kernel.id_apply]
          simp)
  | succ n ih =>
      have hrest :
          0 <
            ((discreteMatrixKernel (fun a b ↦
                Kernel.translate (stepPMF p).toMeasure a {b}) ^ n) x)
              ({x + n} : Set ℤ) := ih x
      have hlast :
          0 <
            (discreteMatrixKernel fun a b ↦
              Kernel.translate (stepPMF p).toMeasure a {b}) (x + n)
              ({x + (n + 1)} : Set ℤ) := by
        have htarget : x + ((n : ℤ) + 1) = (x + n) + 1 := by
          omega
        have hleft : (x + n) + 1 ≠ (x + n) - 1 := by
          omega
        rw [htarget, discreteMatrixKernel_apply_singleton, stepKernel_apply_singleton]
        simpa [hleft] using ENNReal.ofReal_pos.2 hp0
      exact matrixKernel_singleton_pos_succ hrest hlast

/-- When `p < 1`, the monotone left path from `x` to `x - n` gives positive
`n`-step mass. -/
private theorem leftPathMass_pos
    (p : I) (hp1 : (p : ℝ) < 1) (x : ℤ) :
    ∀ n : ℕ,
      0 <
        ((discreteMatrixKernel (fun a b ↦
            Kernel.translate (stepPMF p).toMeasure a {b}) ^ n) x)
          ({x - n} : Set ℤ) := by
  intro n
  induction n generalizing x with
  | zero =>
      -- Proof comment: the zero-step kernel again charges the starting point with mass `1`.
      rw [pow_zero]
      simpa using!
        (show 0 < (Kernel.id x) ({x} : Set ℤ) by
          rw [Kernel.id_apply]
          simp)
  | succ n ih =>
      have hrest :
          0 <
            ((discreteMatrixKernel (fun a b ↦
                Kernel.translate (stepPMF p).toMeasure a {b}) ^ n) x)
              ({x - n} : Set ℤ) := ih x
      have hlast :
          0 <
            (discreteMatrixKernel fun a b ↦
              Kernel.translate (stepPMF p).toMeasure a {b}) (x - n)
              ({x - (n + 1)} : Set ℤ) := by
        have htarget : x - ((n : ℤ) + 1) = (x - n) - 1 := by
          omega
        have hright : (x - n) - 1 ≠ (x - n) + 1 := by
          omega
        rw [htarget, discreteMatrixKernel_apply_singleton, stepKernel_apply_singleton]
        simpa [hright] using ENNReal.ofReal_pos.2 (sub_pos.mpr hp1)
      exact matrixKernel_singleton_pos_succ hrest hlast

/-- For `0 < p < 1`, the matrix kernel of the biased nearest-neighbor walk is
irreducible for counting measure by positive monotone paths. -/
theorem stepMatrixKernel_isIrreducible
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    Kernel.IsIrreducible (Measure.count : Measure ℤ)
      (discreteMatrixKernel fun x y ↦
        Kernel.translate (stepPMF p).toMeasure x {y}) := by
  refine ⟨?_⟩
  intro A hA hcount x
  have hA_nonempty : A.Nonempty := by
    by_contra hA_empty
    simp [Set.not_nonempty_iff_eq_empty.mp hA_empty] at hcount
  rcases hA_nonempty with ⟨y, hyA⟩
  by_cases hxy : x ≤ y
  · let n : ℕ := Int.toNat (y - x)
    have hy : y = x + n := by
      dsimp [n]
      omega
    refine ⟨n, ?_⟩
    have hsingleton :
        0 <
          ((discreteMatrixKernel (fun a b ↦
              Kernel.translate (stepPMF p).toMeasure a {b}) ^ n) x)
            ({y} : Set ℤ) := by
      simpa [hy] using rightPathMass_pos p hp0 x n
    exact lt_of_lt_of_le hsingleton (measure_mono (Set.singleton_subset_iff.mpr hyA))
  · let n : ℕ := Int.toNat (x - y)
    have hy : y = x - n := by
      dsimp [n]
      omega
    refine ⟨n, ?_⟩
    have hsingleton :
        0 <
          ((discreteMatrixKernel (fun a b ↦
              Kernel.translate (stepPMF p).toMeasure a {b}) ^ n) x)
            ({y} : Set ℤ) := by
      simpa [hy] using leftPathMass_pos p hp1 x n
    exact lt_of_lt_of_le hsingleton (measure_mono (Set.singleton_subset_iff.mpr hyA))

end ProbabilityTheory.IntegerWalk

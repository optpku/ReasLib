/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Kernel.InvariantDistributions
public import ReasLib.Probability.Kernel.MatrixAction
public import ReasLib.Probability.Process.Markov.Restart
public import ReasLib.Probability.Process.Markov.ReturnCycle
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Invariant laws and return times of an eight-state chain

This chain has an absorbing state `s2`, a closed positive recurrent class
`{s6, s7, s8}`, and four transient states. Its invariant laws are the convex
combinations of the point mass at `s2` and the stationary law of the closed
class, which has weights `4 / 17`, `5 / 17`, and `8 / 17`. The expected first
positive return times at `s6`, `s7`, and `s8` are the reciprocals of those weights.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 17.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

namespace ProbabilityTheory.EightStateExample

/-- The eight states of the transition matrix. -/
inductive State
  | s1 | s2 | s3 | s4 | s5 | s6 | s7 | s8
  deriving DecidableEq

/-- All eight states in constructor order. -/
protected abbrev State.enumList : List State := [.s1, .s2, .s3, .s4, .s5, .s6, .s7, .s8]

protected theorem State.enumList_getElem?_ctorIdx_eq (x : State) :
    State.enumList[State.ctorIdx x]? = some x := by
  cases x <;> rfl

protected theorem State.enumList_nodup : State.enumList.Nodup := by
  apply List.Nodup.of_map State.ctorIdx
  have h : List.map State.ctorIdx State.enumList = List.range 8 := rfl
  exact h ▸ List.nodup_range

instance instFintypeState : Fintype State where
  elems := Finset.mk (State.enumList : Multiset State)
    (Multiset.coe_nodup.mpr State.enumList_nodup)
  complete x :=
    Finset.mem_mk.mpr (Multiset.mem_coe.mpr
      (List.mem_iff_getElem?.mpr ⟨State.ctorIdx x, State.enumList_getElem?_ctorIdx_eq x⟩))

open State

/-- The eight-state space carries the discrete measurable structure. -/
instance instMeasurableSpaceState : MeasurableSpace State := ⊤

/-- The transition matrix of the eight-state chain, indexed by source state and then target state. -/
@[expose] def transitionMatrix : State → State → ENNReal
  | s1, s2 => 1 / 2
  | s1, s3 => 1 / 3
  | s1, s4 => 1 / 6
  | s2, s2 => 1
  | s3, s4 => 1 / 2
  | s3, s5 => 1 / 2
  | s4, s3 => 1 / 2
  | s4, s5 => 1 / 2
  | s5, s3 => 3 / 4
  | s5, s6 => 1 / 4
  | s6, s7 => 1 / 4
  | s6, s8 => 3 / 4
  | s7, s8 => 1
  | s8, s6 => 1 / 2
  | s8, s7 => 1 / 2
  | _, _ => 0

/-- The invariant weights of the eight-state chain, parameterized by the mass assigned to
the absorbing state `s2`. -/
@[expose] def invariantWeights (t : Set.Icc (0 : ℝ≥0∞) 1) : State → ℝ≥0∞
  | s2 => t.1
  | s6 => (1 - t.1) * ((4 : ℝ≥0∞) / 17)
  | s7 => (1 - t.1) * ((5 : ℝ≥0∞) / 17)
  | s8 => (1 - t.1) * ((8 : ℝ≥0∞) / 17)
  | _ => 0

-- Proof sketch: expand the finite sum over the eight states of `State`; only the masses
-- at `s2`, `s6`, `s7`, and `s8` are nonzero, and their total is
-- `t + (1 - t) * (4 / 17 + 5 / 17 + 8 / 17) = 1`.
/-- The invariant weights sum to one for every mass parameter in the closed unit interval. -/
theorem invariantWeights_sum (t : Set.Icc (0 : ℝ≥0∞) 1) :
    Finset.univ.sum (invariantWeights t) = 1 := by
  have huniv : (Finset.univ : Finset State) = {s1, s2, s3, s4, s5, s6, s7, s8} := by
    -- Enumerate the eight states once so the normalization reduces to explicit ENNReal arithmetic.
    ext x
    cases x <;> simp
  have ht : t.1 ≤ 1 := t.2.2
  have hs : (((4 : ℝ≥0∞) / 17) + (5 / 17)) + (8 / 17) = 1 := by
    have h17 : (17 : ℝ≥0∞) ≠ 0 := by
      norm_num
    have h17_top : (17 : ℝ≥0∞) ≠ ∞ := by
      simp
    -- Combine the three nonzero class weights into the single fraction `17 / 17`.
    calc
      (((4 : ℝ≥0∞) / 17) + (5 / 17)) + (8 / 17)
          = (((4 + 5 : ℝ≥0∞) / 17) + (8 / 17)) := by
              exact congrArg (fun z : ℝ≥0∞ => z + (8 / 17))
                (ENNReal.div_add_div_same (a := (4 : ℝ≥0∞)) (b := (5 : ℝ≥0∞))
                  (c := (17 : ℝ≥0∞)))
      _ = ((4 + 5 + 8 : ℝ≥0∞) / 17) := by
            exact ENNReal.div_add_div_same (a := (4 + 5 : ℝ≥0∞)) (b := (8 : ℝ≥0∞))
              (c := (17 : ℝ≥0∞))
      _ = (17 : ℝ≥0∞) / 17 := by
            norm_num
      _ = 1 := ENNReal.div_self h17 h17_top
  have hs' : ((4 : ℝ≥0∞) / 17) + ((5 / 17) + (8 / 17)) = 1 := by
    simpa [add_assoc] using hs
  rw [huniv]
  -- After the zero states disappear, factor out the common mass `(1 - t)` on `{s6,s7,s8}`.
  simp only [Finset.mem_insert, reduceCtorEq, Finset.mem_singleton, or_self, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton, invariantWeights]
  rw [← mul_add, ← mul_add, hs', mul_one]
  simpa [add_assoc] using add_tsub_cancel_of_le ht

/-- The invariant probability distribution with mass `t` at the absorbing state `s2` and
remaining mass distributed over the positive recurrent class `{s6, s7, s8}` in the proportions
`4 : 5 : 8`. -/
@[expose] def invariantDistribution (t : Set.Icc (0 : ℝ≥0∞) 1) :
    ProbabilityMeasure State :=
  ⟨(PMF.ofFintype (invariantWeights t) (invariantWeights_sum t)).toMeasure,
    inferInstance⟩

/-- The explicit invariant distribution assigns mass `invariantWeights t x` to the singleton
`{x}`. -/
theorem invariantDistribution_apply_singleton (t : Set.Icc (0 : ℝ≥0∞) 1)
    (x : State) :
    (invariantDistribution t : Measure State) {x} =
      invariantWeights t x := by
  change (PMF.ofFintype (invariantWeights t) (invariantWeights_sum t)).toMeasure {x} =
    invariantWeights t x
  rw [PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x), PMF.ofFintype_apply]

/-- The invariant weights satisfy the column-balance equations of the eight-state transition
matrix. -/
theorem invariantWeights_column_balance (t : Set.Icc (0 : ℝ≥0∞) 1)
    (x : State) :
    ∑' y : State, invariantWeights t y * transitionMatrix y x =
      invariantWeights t x := by
  -- Check the eight target states explicitly; only the displayed incoming edges contribute.
  cases x
  · have hsupport :
        ∀ y ∉ (∅ : Finset State),
          invariantWeights t y * transitionMatrix y s1 = 0 := by
      intro y hy
      cases y <;> simp [invariantWeights, transitionMatrix]
    rw [tsum_eq_sum hsupport]
    simp [invariantWeights]
  · have hsupport :
        ∀ y ∉ ({s2} : Finset State),
          invariantWeights t y * transitionMatrix y s2 = 0 := by
      intro y hy
      cases y <;> simp [invariantWeights, transitionMatrix] at hy ⊢
    rw [tsum_eq_sum hsupport]
    simp [invariantWeights, transitionMatrix]
  · have hsupport :
        ∀ y ∉ (∅ : Finset State),
          invariantWeights t y * transitionMatrix y s3 = 0 := by
      intro y hy
      cases y <;> simp [invariantWeights, transitionMatrix]
    rw [tsum_eq_sum hsupport]
    simp [invariantWeights]
  · have hsupport :
        ∀ y ∉ (∅ : Finset State),
          invariantWeights t y * transitionMatrix y s4 = 0 := by
      intro y hy
      cases y <;> simp [invariantWeights, transitionMatrix]
    rw [tsum_eq_sum hsupport]
    simp [invariantWeights]
  · have hsupport :
        ∀ y ∉ (∅ : Finset State),
          invariantWeights t y * transitionMatrix y s5 = 0 := by
      intro y hy
      cases y <;> simp [invariantWeights, transitionMatrix]
    rw [tsum_eq_sum hsupport]
    simp [invariantWeights]
  · have hsupport :
        ∀ y ∉ ({s8} : Finset State),
          invariantWeights t y * transitionMatrix y s6 = 0 := by
      intro y hy
      cases y <;> simp [invariantWeights, transitionMatrix] at hy ⊢
    rw [tsum_eq_sum hsupport]
    calc
      ∑ y ∈ ({s8} : Finset State),
          invariantWeights t y * transitionMatrix y s6
          = ((1 - t.1) * ((8 : ℝ≥0∞) / 17)) * (1 / 2) := by
              simp [invariantWeights, transitionMatrix]
      _ = (1 - t.1) * (((8 : ℝ≥0∞) / 17) * (1 / 2)) := by
            rw [mul_assoc]
      _ = (1 - t.1) * ((4 : ℝ≥0∞) / 17) := by
            have h817_ne_top : ((8 : ℝ≥0∞) / 17) ≠ ∞ := by
              exact ENNReal.div_ne_top (by norm_num) (by norm_num)
            have hhalf_ne_top : (1 / 2 : ℝ≥0∞) ≠ ∞ := by
              exact ENNReal.div_ne_top (by norm_num) (by norm_num)
            have hleft : (((8 : ℝ≥0∞) / 17) * (1 / 2 : ℝ≥0∞)) ≠ ∞ := by
              exact ENNReal.mul_ne_top h817_ne_top hhalf_ne_top
            have hright : ((4 : ℝ≥0∞) / 17) ≠ ∞ := by
              exact ENNReal.div_ne_top (by norm_num) (by norm_num)
            congr 1
            rw [← ENNReal.toReal_eq_toReal_iff' hleft hright]
            rw [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_div]
            norm_num
      _ = invariantWeights t s6 := by
            simp [invariantWeights]
  · have hsupport :
        ∀ y ∉ ({s6, s8} : Finset State),
          invariantWeights t y * transitionMatrix y s7 = 0 := by
      intro y hy
      cases y <;> simp [invariantWeights, transitionMatrix] at hy ⊢
    rw [tsum_eq_sum hsupport]
    calc
      ∑ y ∈ ({s6, s8} : Finset State),
          invariantWeights t y * transitionMatrix y s7
          = (((1 - t.1) * ((4 : ℝ≥0∞) / 17)) * (1 / 4)) +
              (((1 - t.1) * ((8 : ℝ≥0∞) / 17)) * (1 / 2)) := by
                simp [Finset.sum_insert, invariantWeights, transitionMatrix]
      _ = (1 - t.1) * ((((4 : ℝ≥0∞) / 17) * (1 / 4)) + (((8 : ℝ≥0∞) / 17) * (1 / 2))) := by
            rw [mul_assoc, mul_assoc, ← mul_add]
      _ = (1 - t.1) * ((5 : ℝ≥0∞) / 17) := by
            have h417_ne_top : ((4 : ℝ≥0∞) / 17) ≠ ∞ := by
              exact ENNReal.div_ne_top (by norm_num) (by norm_num)
            have h817_ne_top : ((8 : ℝ≥0∞) / 17) ≠ ∞ := by
              exact ENNReal.div_ne_top (by norm_num) (by norm_num)
            have hquarter_ne_top : (1 / 4 : ℝ≥0∞) ≠ ∞ := by
              exact ENNReal.div_ne_top (by norm_num) (by norm_num)
            have hhalf_ne_top : (1 / 2 : ℝ≥0∞) ≠ ∞ := by
              exact ENNReal.div_ne_top (by norm_num) (by norm_num)
            have hleft1 :
                ((4 : ℝ≥0∞) / 17) * (1 / 4 : ℝ≥0∞) ≠ ∞ := by
              exact ENNReal.mul_ne_top h417_ne_top hquarter_ne_top
            have hleft2 :
                ((8 : ℝ≥0∞) / 17) * (1 / 2 : ℝ≥0∞) ≠ ∞ := by
              exact ENNReal.mul_ne_top h817_ne_top hhalf_ne_top
            have hleft :
                (((4 : ℝ≥0∞) / 17) * (1 / 4 : ℝ≥0∞)) +
                  (((8 : ℝ≥0∞) / 17) * (1 / 2 : ℝ≥0∞)) ≠ ∞ := by
              exact ENNReal.add_ne_top.2 ⟨hleft1, hleft2⟩
            have hright : ((5 : ℝ≥0∞) / 17) ≠ ∞ := by
              exact ENNReal.div_ne_top (by norm_num) (by norm_num)
            congr 1
            rw [← ENNReal.toReal_eq_toReal_iff' hleft hright]
            rw [ENNReal.toReal_add hleft1 hleft2, ENNReal.toReal_mul, ENNReal.toReal_mul,
              ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_div,
              ENNReal.toReal_div]
            norm_num
      _ = invariantWeights t s7 := by
            simp [invariantWeights]
  · have hsupport :
        ∀ y ∉ ({s6, s7} : Finset State),
          invariantWeights t y * transitionMatrix y s8 = 0 := by
      intro y hy
      cases y <;> simp [invariantWeights, transitionMatrix] at hy ⊢
    rw [tsum_eq_sum hsupport]
    calc
      ∑ y ∈ ({s6, s7} : Finset State),
          invariantWeights t y * transitionMatrix y s8
          = (((1 - t.1) * ((4 : ℝ≥0∞) / 17)) * (3 / 4)) +
              (((1 - t.1) * ((5 : ℝ≥0∞) / 17)) * 1) := by
                simp [Finset.sum_insert, invariantWeights, transitionMatrix]
      _ = (1 - t.1) * ((((4 : ℝ≥0∞) / 17) * (3 / 4)) + (((5 : ℝ≥0∞) / 17) * 1)) := by
            rw [mul_assoc, mul_assoc, ← mul_add]
      _ = (1 - t.1) * ((8 : ℝ≥0∞) / 17) := by
            have h417_ne_top : ((4 : ℝ≥0∞) / 17) ≠ ∞ := by
              exact ENNReal.div_ne_top (by norm_num) (by norm_num)
            have h517_ne_top : ((5 : ℝ≥0∞) / 17) ≠ ∞ := by
              exact ENNReal.div_ne_top (by norm_num) (by norm_num)
            have hthreeQuarter_ne_top : (3 / 4 : ℝ≥0∞) ≠ ∞ := by
              exact ENNReal.div_ne_top (by norm_num) (by norm_num)
            have hleft1 :
                ((4 : ℝ≥0∞) / 17) * (3 / 4 : ℝ≥0∞) ≠ ∞ := by
              exact ENNReal.mul_ne_top h417_ne_top hthreeQuarter_ne_top
            have hleft2 :
                ((5 : ℝ≥0∞) / 17) * (1 : ℝ≥0∞) ≠ ∞ := by
              exact ENNReal.mul_ne_top h517_ne_top (by simp)
            have hleft :
                (((4 : ℝ≥0∞) / 17) * (3 / 4 : ℝ≥0∞)) +
                  (((5 : ℝ≥0∞) / 17) * (1 : ℝ≥0∞)) ≠ ∞ := by
              exact ENNReal.add_ne_top.2 ⟨hleft1, hleft2⟩
            have hright : ((8 : ℝ≥0∞) / 17) ≠ ∞ := by
              exact ENNReal.div_ne_top (by norm_num) (by norm_num)
            congr 1
            rw [← ENNReal.toReal_eq_toReal_iff' hleft hright]
            rw [ENNReal.toReal_add hleft1 hleft2, ENNReal.toReal_mul, ENNReal.toReal_mul,
              ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_div]
            norm_num
      _ = invariantWeights t s8 := by
            simp [invariantWeights]

/-- Each probability law in the explicit family is invariant under the eight-state matrix kernel. -/
theorem invariantDistribution_isInvariant (t : Set.Icc (0 : ℝ≥0∞) 1) :
    Kernel.Invariant (discreteMatrixKernel transitionMatrix)
      (invariantDistribution t : Measure State) := by
  apply (discreteMatrixKernel_invariant_iff transitionMatrix _).2
  intro x
  simpa only [invariantDistribution_apply_singleton] using invariantWeights_column_balance t x

/-- Every probability measure invariant under the eight-state matrix kernel assigns zero mass to
the transient states `s1`, `s3`, `s4`, and `s5`. -/
theorem invariantMass_transientStates_eq_zero (μ : ProbabilityMeasure State)
    (hμ : Kernel.Invariant (discreteMatrixKernel transitionMatrix)
      (μ : Measure State)) :
    (μ : Measure State) {s1} = 0 ∧
      (μ : Measure State) {s3} = 0 ∧
      (μ : Measure State) {s4} = 0 ∧
      (μ : Measure State) {s5} = 0 := by
  have hfin : ∀ x : State, (μ : Measure State) {x} < ∞ :=
    fun x ↦ measure_lt_top (μ : Measure State) {x}
  have hbalance := (discreteMatrixKernel_invariant_iff transitionMatrix _).1 hμ
  have hs1balance := hbalance s1
  have hs1 : (μ : Measure State) {s1} = 0 := by
    -- The state `s1` has no incoming edge, so invariance forces its singleton mass to vanish.
    have hsupport :
        ∀ y ∉ (∅ : Finset State),
          (μ : Measure State) {y} * transitionMatrix y s1 = 0 := by
      intro y hy
      cases y <;> simp [transitionMatrix]
    rw [tsum_eq_sum hsupport] at hs1balance
    simpa [transitionMatrix] using hs1balance.symm
  have hs1r : ((μ : Measure State) {s1}).toReal = 0 := by
    simp [hs1]
  have hs3balance := hbalance s3
  have hs3 :
      ((μ : Measure State) {s1} * (1 / 3 : ℝ≥0∞)) +
          (((μ : Measure State) {s4} * (1 / 2 : ℝ≥0∞)) +
            ((μ : Measure State) {s5} * (3 / 4 : ℝ≥0∞))) =
        (μ : Measure State) {s3} := by
    -- Rewrite the balance equation at `s3` into the explicit incoming-edge formula.
    have hsupport :
        ∀ y ∉ ({s1, s4, s5} : Finset State),
          (μ : Measure State) {y} * transitionMatrix y s3 = 0 := by
      intro y hy
      cases y <;> simp [transitionMatrix] at hy ⊢
    rw [tsum_eq_sum hsupport] at hs3balance
    simpa [Finset.sum_insert, transitionMatrix, add_assoc, add_left_comm, add_comm] using
      hs3balance
  have hs4balance := hbalance s4
  have hs4 :
      ((μ : Measure State) {s1} * (1 / 6 : ℝ≥0∞)) +
          ((μ : Measure State) {s3} * (1 / 2 : ℝ≥0∞)) =
        (μ : Measure State) {s4} := by
    -- Rewrite the balance equation at `s4` into the explicit incoming-edge formula.
    have hsupport :
        ∀ y ∉ ({s1, s3} : Finset State),
          (μ : Measure State) {y} * transitionMatrix y s4 = 0 := by
      intro y hy
      cases y <;> simp [transitionMatrix] at hy ⊢
    rw [tsum_eq_sum hsupport] at hs4balance
    simpa [Finset.sum_insert, transitionMatrix, add_assoc, add_left_comm, add_comm] using
      hs4balance
  have hs5balance := hbalance s5
  have hs5 :
      ((μ : Measure State) {s3} * (1 / 2 : ℝ≥0∞)) +
          ((μ : Measure State) {s4} * (1 / 2 : ℝ≥0∞)) =
        (μ : Measure State) {s5} := by
    -- Rewrite the balance equation at `s5` into the explicit incoming-edge formula.
    have hsupport :
        ∀ y ∉ ({s3, s4} : Finset State),
          (μ : Measure State) {y} * transitionMatrix y s5 = 0 := by
      intro y hy
      cases y <;> simp [transitionMatrix] at hy ⊢
    rw [tsum_eq_sum hsupport] at hs5balance
    simpa [Finset.sum_insert, transitionMatrix, add_assoc, add_left_comm, add_comm] using
      hs5balance
  have hs1third_ne_top :
      (μ : Measure State) {s1} * (1 / 3 : ℝ≥0∞) ≠ ∞ := by
    exact ENNReal.mul_ne_top (hfin s1).ne (by simp)
  have hs1sixth_ne_top :
      (μ : Measure State) {s1} * (1 / 6 : ℝ≥0∞) ≠ ∞ := by
    exact ENNReal.mul_ne_top (hfin s1).ne (by simp)
  have hs3half_ne_top :
      (μ : Measure State) {s3} * (1 / 2 : ℝ≥0∞) ≠ ∞ := by
    exact ENNReal.mul_ne_top (hfin s3).ne (by simp)
  have hs4half_ne_top :
      (μ : Measure State) {s4} * (1 / 2 : ℝ≥0∞) ≠ ∞ := by
    exact ENNReal.mul_ne_top (hfin s4).ne (by simp)
  have hs5threeQuarters_ne_top :
      (μ : Measure State) {s5} * (3 / 4 : ℝ≥0∞) ≠ ∞ := by
    have hthreeQuarters_ne_top : (3 / 4 : ℝ≥0∞) ≠ ∞ := by
      exact ENNReal.div_ne_top (by norm_num) (by norm_num)
    exact ENNReal.mul_ne_top (hfin s5).ne hthreeQuarters_ne_top
  have hs45_ne_top :
      (μ : Measure State) {s4} * (1 / 2 : ℝ≥0∞) +
        (μ : Measure State) {s5} * (3 / 4 : ℝ≥0∞) ≠ ∞ := by
    exact ENNReal.add_ne_top.2 ⟨hs4half_ne_top, hs5threeQuarters_ne_top⟩
  have hs3r := congrArg ENNReal.toReal hs3
  have hs4r := congrArg ENNReal.toReal hs4
  have hs5r := congrArg ENNReal.toReal hs5
  rw [ENNReal.toReal_add hs1third_ne_top hs45_ne_top] at hs3r
  rw [ENNReal.toReal_add hs4half_ne_top hs5threeQuarters_ne_top] at hs3r
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul] at hs3r
  rw [ENNReal.toReal_add hs1sixth_ne_top hs3half_ne_top, ENNReal.toReal_mul,
    ENNReal.toReal_mul] at hs4r
  rw [ENNReal.toReal_add hs3half_ne_top hs4half_ne_top, ENNReal.toReal_mul,
    ENNReal.toReal_mul] at hs5r
  norm_num at hs3r hs4r hs5r
  have hs3zero :
      ((μ : Measure State) {s3}).toReal = 0 := by
    -- Solve the three linear equations on the transient triangle in `ℝ`.
    linarith [hs1r, hs3r, hs4r, hs5r]
  have hs4zero :
      ((μ : Measure State) {s4}).toReal = 0 := by
    linarith [hs4r, hs1r, hs3zero]
  have hs5zero :
      ((μ : Measure State) {s5}).toReal = 0 := by
    linarith [hs5r, hs3zero, hs4zero]
  have hs3eq : (μ : Measure State) {s3} = 0 := by
    rcases (ENNReal.toReal_eq_zero_iff _).1 hs3zero with hs3eq | hs3eq
    · exact hs3eq
    · exact False.elim ((hfin s3).ne hs3eq)
  have hs4eq : (μ : Measure State) {s4} = 0 := by
    rcases (ENNReal.toReal_eq_zero_iff _).1 hs4zero with hs4eq | hs4eq
    · exact hs4eq
    · exact False.elim ((hfin s4).ne hs4eq)
  have hs5eq : (μ : Measure State) {s5} = 0 := by
    rcases (ENNReal.toReal_eq_zero_iff _).1 hs5zero with hs5eq | hs5eq
    · exact hs5eq
    · exact False.elim ((hfin s5).ne hs5eq)
  exact ⟨hs1, hs3eq, hs4eq, hs5eq⟩

/-- For an invariant probability measure, the masses at `s6`, `s7`, and `s8` are respectively
`4 / 17`, `5 / 17`, and `8 / 17` times the mass outside the absorbing state `s2`. -/
theorem invariantMass_closedClass_formula (μ : ProbabilityMeasure State)
    (hμ : Kernel.Invariant (discreteMatrixKernel transitionMatrix)
      (μ : Measure State)) :
    (μ : Measure State) {s6} =
        (1 - (μ : Measure State) {s2}) * ((4 : ℝ≥0∞) / 17) ∧
      (μ : Measure State) {s7} =
        (1 - (μ : Measure State) {s2}) * ((5 : ℝ≥0∞) / 17) ∧
      (μ : Measure State) {s8} =
        (1 - (μ : Measure State) {s2}) * ((8 : ℝ≥0∞) / 17) := by
  rcases invariantMass_transientStates_eq_zero μ hμ with ⟨hs1, hs3, hs4, hs5⟩
  have hfin : ∀ x : State, (μ : Measure State) {x} < ∞ :=
    fun x ↦ measure_lt_top (μ : Measure State) {x}
  have hbalance := (discreteMatrixKernel_invariant_iff transitionMatrix _).1 hμ
  have hs6balance := hbalance s6
  have hs6 :
      ((μ : Measure State) {s5} * (1 / 4 : ℝ≥0∞)) +
          ((μ : Measure State) {s8} * (1 / 2 : ℝ≥0∞)) =
        (μ : Measure State) {s6} := by
    -- Rewrite the balance equation at `s6`.
    have hsupport :
        ∀ y ∉ ({s5, s8} : Finset State),
          (μ : Measure State) {y} * transitionMatrix y s6 = 0 := by
      intro y hy
      cases y <;> simp [transitionMatrix] at hy ⊢
    rw [tsum_eq_sum hsupport] at hs6balance
    simpa [Finset.sum_insert, transitionMatrix, add_assoc, add_left_comm, add_comm] using
      hs6balance
  have hs7balance := hbalance s7
  have hs7 :
      ((μ : Measure State) {s6} * (1 / 4 : ℝ≥0∞)) +
          ((μ : Measure State) {s8} * (1 / 2 : ℝ≥0∞)) =
        (μ : Measure State) {s7} := by
    -- Rewrite the balance equation at `s7`.
    have hsupport :
        ∀ y ∉ ({s6, s8} : Finset State),
          (μ : Measure State) {y} * transitionMatrix y s7 = 0 := by
      intro y hy
      cases y <;> simp [transitionMatrix] at hy ⊢
    rw [tsum_eq_sum hsupport] at hs7balance
    simpa [Finset.sum_insert, transitionMatrix, add_assoc, add_left_comm, add_comm] using
      hs7balance
  have hsum :
      ∑ x ∈ (Finset.univ : Finset State), (μ : Measure State) {x} = 1 := by
    -- On the finite state space, the total mass is the sum of the singleton masses.
    rw [sum_measure_singleton (μ := (μ : Measure State))
      (s := (Finset.univ : Finset State))]
    simp
  have hs5quarter_ne_top :
      (μ : Measure State) {s5} * (1 / 4 : ℝ≥0∞) ≠ ∞ := by
    exact ENNReal.mul_ne_top (hfin s5).ne (by simp)
  have hs6quarter_ne_top :
      (μ : Measure State) {s6} * (1 / 4 : ℝ≥0∞) ≠ ∞ := by
    exact ENNReal.mul_ne_top (hfin s6).ne (by simp)
  have hs8half_ne_top :
      (μ : Measure State) {s8} * (1 / 2 : ℝ≥0∞) ≠ ∞ := by
    exact ENNReal.mul_ne_top (hfin s8).ne (by simp)
  have hs6r := congrArg ENNReal.toReal hs6
  have hs7r := congrArg ENNReal.toReal hs7
  have hsumr := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add hs5quarter_ne_top hs8half_ne_top, ENNReal.toReal_mul,
    ENNReal.toReal_mul] at hs6r
  rw [ENNReal.toReal_add hs6quarter_ne_top hs8half_ne_top, ENNReal.toReal_mul,
    ENNReal.toReal_mul] at hs7r
  rw [ENNReal.toReal_sum fun x _ ↦ (hfin x).ne] at hsumr
  norm_num at hs6r hs7r
  have hs6r' :
      ((μ : Measure State) {s8}).toReal / 2 =
        ((μ : Measure State) {s6}).toReal := by
    simpa [hs5, div_eq_mul_inv] using hs6r
  have hsumr' :
      ((μ : Measure State) {s2}).toReal +
          ((μ : Measure State) {s6}).toReal +
          ((μ : Measure State) {s7}).toReal +
          ((μ : Measure State) {s8}).toReal = 1 := by
    have huniv : (Finset.univ : Finset State) = {s1, s2, s3, s4, s5, s6, s7, s8} := by
      ext x
      cases x <;> simp
    rw [huniv] at hsumr
    simpa [hs1, hs3, hs4, hs5, add_assoc, add_left_comm, add_comm] using hsumr
  have hs6target_ne_top :
      (1 - (μ : Measure State) {s2}) * ((4 : ℝ≥0∞) / 17) ≠ ∞ := by
    exact ENNReal.mul_ne_top (ENNReal.sub_ne_top (by simp))
      (ENNReal.div_ne_top (by norm_num) (by norm_num))
  have hs7target_ne_top :
      (1 - (μ : Measure State) {s2}) * ((5 : ℝ≥0∞) / 17) ≠ ∞ := by
    exact ENNReal.mul_ne_top (ENNReal.sub_ne_top (by simp))
      (ENNReal.div_ne_top (by norm_num) (by norm_num))
  have hs8target_ne_top :
      (1 - (μ : Measure State) {s2}) * ((8 : ℝ≥0∞) / 17) ≠ ∞ := by
    exact ENNReal.mul_ne_top (ENNReal.sub_ne_top (by simp))
      (ENNReal.div_ne_top (by norm_num) (by norm_num))
  have hs6real :
      ((μ : Measure State) {s6}).toReal =
        (((1 - (μ : Measure State) {s2}) * ((4 : ℝ≥0∞) / 17)).toReal) := by
    -- Solve the closed-class balance system together with total mass `1`.
    rw [ENNReal.toReal_mul, ENNReal.toReal_div,
      ENNReal.toReal_sub_of_le
        (by
          calc
            (μ : Measure State) {s2} ≤ (μ : Measure State) Set.univ := by
              exact measure_mono (by simp)
            _ = 1 := by simp)
        (by simp)]
    norm_num
    linarith [hs6r', hs7r, hsumr']
  have hs7real :
      ((μ : Measure State) {s7}).toReal =
        (((1 - (μ : Measure State) {s2}) * ((5 : ℝ≥0∞) / 17)).toReal) := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_div,
      ENNReal.toReal_sub_of_le
        (by
          calc
            (μ : Measure State) {s2} ≤ (μ : Measure State) Set.univ := by
              exact measure_mono (by simp)
            _ = 1 := by simp)
        (by simp)]
    norm_num
    linarith [hs6r', hs7r, hsumr']
  have hs8real :
      ((μ : Measure State) {s8}).toReal =
        (((1 - (μ : Measure State) {s2}) * ((8 : ℝ≥0∞) / 17)).toReal) := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_div,
      ENNReal.toReal_sub_of_le
        (by
          calc
            (μ : Measure State) {s2} ≤ (μ : Measure State) Set.univ := by
              exact measure_mono (by simp)
            _ = 1 := by simp)
        (by simp)]
    norm_num
    linarith [hs6r', hs7r, hsumr']
  have hs6eq :
      (μ : Measure State) {s6} =
        (1 - (μ : Measure State) {s2}) * ((4 : ℝ≥0∞) / 17) := by
    exact (ENNReal.toReal_eq_toReal_iff' (hfin s6).ne hs6target_ne_top).1 hs6real
  have hs7eq :
      (μ : Measure State) {s7} =
        (1 - (μ : Measure State) {s2}) * ((5 : ℝ≥0∞) / 17) := by
    exact (ENNReal.toReal_eq_toReal_iff' (hfin s7).ne hs7target_ne_top).1 hs7real
  have hs8eq :
      (μ : Measure State) {s8} =
        (1 - (μ : Measure State) {s2}) * ((8 : ℝ≥0∞) / 17) := by
    exact (ENNReal.toReal_eq_toReal_iff' (hfin s8).ne hs8target_ne_top).1 hs8real
  exact ⟨hs6eq, hs7eq, hs8eq⟩

-- Proof sketch: the only closed communicating classes of the eight-state chain are the absorbing singleton
-- `{s2}` and the irreducible class `{s6, s7, s8}`. Every invariant distribution is therefore a
-- convex combination of the Dirac mass at `s2` and the unique stationary distribution on
-- `{s6, s7, s8}`, whose weights are `4 / 17`, `5 / 17`, and `8 / 17`.
/-- The invariant distributions of the eight-state matrix kernel are exactly the convex
combinations of the absorbing law at `s2` and the stationary law on `{s6, s7, s8}` with weights
`4 / 17`, `5 / 17`, and `8 / 17`. -/
theorem invariantDistributions_eq_range :
    invariantDistributions (discreteMatrixKernel transitionMatrix) =
      Set.range invariantDistribution :=
  by
    ext μ
    constructor
    · intro hμ
      let t : Set.Icc (0 : ℝ≥0∞) 1 :=
        ⟨(μ : Measure State) {s2}, by
          constructor
          · simp
          · calc
              (μ : Measure State) {s2} ≤ (μ : Measure State) Set.univ := by
                exact measure_mono (by simp)
              _ = 1 := by simp⟩
      have hμinv :
          Kernel.Invariant (discreteMatrixKernel transitionMatrix)
            (μ : Measure State) :=
        (mem_invariantDistributions_iff _ _).1 hμ
      rcases invariantMass_transientStates_eq_zero μ hμinv with
        ⟨hs1, hs3, hs4, hs5⟩
      rcases invariantMass_closedClass_formula μ hμinv with
        ⟨hs6, hs7, hs8⟩
      refine ⟨t, ?_⟩
      apply ProbabilityMeasure.toMeasure_injective
      refine Measure.ext_of_singleton fun x ↦ ?_
      -- The invariant law is determined by its singleton masses on the finite discrete state space.
      cases x
      · rw [invariantDistribution_apply_singleton]
        simp [invariantWeights, hs1]
      · rw [invariantDistribution_apply_singleton]
        simp [invariantWeights, t]
      · rw [invariantDistribution_apply_singleton]
        simp [invariantWeights, hs3]
      · rw [invariantDistribution_apply_singleton]
        simp [invariantWeights, hs4]
      · rw [invariantDistribution_apply_singleton]
        simp [invariantWeights, hs5]
      · rw [invariantDistribution_apply_singleton]
        simp [invariantWeights, hs6, t]
      · rw [invariantDistribution_apply_singleton]
        simp [invariantWeights, hs7, t]
      · rw [invariantDistribution_apply_singleton]
        simp [invariantWeights, hs8, t]
    · rintro ⟨t, rfl⟩
      -- The explicit family already satisfies the singleton balance equations, hence is invariant.
      exact (mem_invariantDistributions_iff _ _).2
        (invariantDistribution_isInvariant t)

/-- State `s2` has one-step self-transition probability one. -/
theorem isAbsorbing_s2 :
    IsAbsorbingState transitionMatrix s2 := by
  -- The absorbing-state predicate is exactly the one-step self-transition being `1`.
  simp [IsAbsorbingState, transitionMatrix]

section Realization

open scoped ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω]
variable {P : State → ProbabilityMeasure Ω} {X : ℕ → Ω → State}
variable [IsMarkovProcessRealization
  (fun n : ℕ ↦ discreteMatrixKernel transitionMatrix ^ n) P X]

/-- The positive-time hit event of a fixed state is measurable. -/
private theorem figure17_1_measurableSet_exists_positiveEq
    (hX_meas : ∀ n : ℕ, Measurable (X n)) (x : State) :
    MeasurableSet {ω | ∃ n : ℕ, 0 < n ∧ X n ω = x} := by
  have hUnion :
      {ω | ∃ n : ℕ, 0 < n ∧ X n ω = x} = ⋃ n : ℕ, {ω | 0 < n ∧ X n ω = x} := by
    ext ω
    simp
  rw [hUnion]
  refine MeasurableSet.iUnion fun n ↦ ?_
  by_cases hn : 0 < n
  · have hset : {ω | 0 < n ∧ X n ω = x} = X n ⁻¹' ({x} : Set State) := by
      ext ω
      simp [hn]
    rw [hset]
    exact (hX_meas n) (measurableSet_singleton x)
  · have hset : {ω | 0 < n ∧ X n ω = x} = (∅ : Set Ω) := by
      ext ω
      simp [hn]
    rw [hset]
    simp

omit [MeasurableSpace Ω] in
/-- A state-membership event at time `j ≤ n` is measurable for the
generated filtration at time `n`. -/
private theorem figure17_1_measurableSet_mem_of_le_generatedFiltration
    {j n : ℕ} (hjn : j ≤ n) (A : Set State) :
    MeasurableSet[generatedFiltrationSpace X n] {ω | X j ω ∈ A} := by
  have hXj_meas : Measurable[generatedFiltrationSpace X n] (X j) := by
    refine Measurable.of_comap_le ?_
    exact le_iSup_of_le j <| le_iSup_of_le hjn le_rfl
  simpa [Set.preimage, Set.mem_ofPred_eq] using hXj_meas MeasurableSet.of_discrete

/-- A countable union of real-null events is again real-null. -/
private theorem figure17_1_measureReal_iUnion_null
    (μ : Measure Ω) [IsFiniteMeasure μ] (A : ℕ → Set Ω)
    (hA_zero : ∀ n : ℕ, μ.real (A n) = 0) :
    μ.real (⋃ n : ℕ, A n) = 0 := by
  have hA_zero_ennreal : ∀ n : ℕ, μ (A n) = 0 := by
    intro n
    rcases (ENNReal.toReal_eq_zero_iff (μ (A n))).mp (by simpa [Measure.real_def] using hA_zero n) with
      hzero | htop
    · exact hzero
    · exact False.elim (measure_ne_top μ (A n) htop)
  have hUnion_zero : μ (⋃ n : ℕ, A n) = 0 := measure_iUnion_null hA_zero_ennreal
  simp [Measure.real_def, hUnion_zero]

/-- The probability of a one-step state slice is exactly the
corresponding matrix entry of the eight-state chain. -/
private theorem figure17_1_timeOne_stateEvent
    (x y : State) :
    (P x : Measure Ω) {ω | X 1 ω = y} = transitionMatrix x y := by
  let hReal :
      IsMarkovProcessRealization
        (fun k : ℕ ↦ discreteMatrixKernel transitionMatrix ^ k) P X := inferInstance
  have hTransition :
      ((P x : Measure Ω).map (X 1)) ({y} : Set State) =
        ((discreteMatrixKernel transitionMatrix ^ 1) x) ({y} : Set State) :=
    congrArg (fun μ : Measure State ↦ μ ({y} : Set State))
      (hReal.transition_eq x 1)
  rw [pow_one, discreteMatrixKernel_apply_singleton] at hTransition
  -- Proof comment: evaluate the time-one marginal on the singleton `{y}` and identify it with
  -- the corresponding discrete matrix entry.
  simpa [Measure.map_apply, hReal.measurable_process 1] using! hTransition

/-- The probability of a one-step state slice is exactly the
corresponding matrix entry of the eight-state chain. -/
private theorem figure17_1_timeOne_stateEvent_real
    (x y : State) :
    (P x : Measure Ω).real {ω | X 1 ω = y} = (transitionMatrix x y).toReal := by
  -- Proof comment: convert the one-time marginal identity to a singleton probability statement.
  simpa [Measure.real_def] using
    congrArg ENNReal.toReal (figure17_1_timeOne_stateEvent (P := P) (X := X) x y)

/-- A positive-probability event whose intersection with the
positive-time return event is null forces transience. -/
private theorem figure17_1_transient_of_escapeEvent
    (x : State) {A : Set Ω}
    (hA_pos : 0 < (P x : Measure Ω).real A)
    (hA_hit_zero :
      (P x : Measure Ω).real (A ∩ {ω | ∃ n : ℕ, 0 < n ∧ X n ω = x}) = 0) :
    IsTransientState P X x := by
  let μ : Measure Ω := P x
  let hReal :
      IsMarkovProcessRealization
        (fun k : ℕ ↦ discreteMatrixKernel transitionMatrix ^ k) P X := inferInstance
  let hitEvent : Set Ω := {ω | ∃ n : ℕ, 0 < n ∧ X n ω = x}
  have hhit_meas : MeasurableSet hitEvent :=
    figure17_1_measurableSet_exists_positiveEq (X := X) hReal.measurable_process x
  have hA_le_compl : μ.real A ≤ μ.real hitEventᶜ := by
    -- Proof comment: removing a null intersection with the return event leaves the same mass
    -- inside the complement of that return event.
    calc
      μ.real A = μ.real (A \ hitEvent) := by
        symm
        exact MeasureTheory.measureReal_sdiff_null' (μ := μ) (s₁ := A) (s₂ := hitEvent) hA_hit_zero
      _ ≤ μ.real hitEventᶜ := by
        refine measureReal_mono ?_
        intro ω hω
        exact hω.2
  have hhit_le : μ.real hitEvent ≤ 1 - μ.real A := by
    have hcompl : μ.real hitEventᶜ = 1 - μ.real hitEvent :=
      probReal_compl_eq_one_sub (μ := μ) hhit_meas
    linarith
  -- Proof comment: the return event misses at least the positive mass of `A`, so its
  -- probability is strictly smaller than `1`.
  rw [IsTransientState, everHitsProbability_def]
  linarith

/-- Every power of the the eight-state chain kernel started from `s2` is the
Dirac mass at `s2`. -/
private theorem figure17_1_absorbingState_pow_dirac (n : ℕ) :
    (discreteMatrixKernel transitionMatrix ^ n) s2 = Measure.dirac s2 := by
  induction n with
  | zero =>
      -- Proof comment: the zero-step kernel is the identity kernel, hence gives the initial
      -- Dirac law.
      rw [Measure.ext_iff_singleton]
      intro y
      change (Kernel.id s2) ({y} : Set State) = (Measure.dirac s2) ({y} : Set State)
      rw [Kernel.id_apply]
  | succ n hn =>
      -- Proof comment: one more step from `s2` still stays at `s2`, so the Dirac law is
      -- preserved by Chapman-Kolmogorov.
      rw [Measure.ext_iff_singleton]
      intro y
      rw [Kernel.pow_succ_apply_eq_lintegral _ n s2 (measurableSet_singleton y)]
      simp_rw [discreteMatrixKernel_apply_singleton]
      rw [hn]
      rw [MeasureTheory.lintegral_fintype]
      fin_cases y <;> simp [transitionMatrix, Pi.single_apply]

/-- Once the chain enters the absorbing state `s2`, it cannot hit
`s1` again at any later deterministic time. -/
private theorem figure17_1_state2_pow_singleton_eq_zero (n : ℕ) :
    (((discreteMatrixKernel transitionMatrix ^ n) s2)
      ({s1} : Set State)) = 0 := by
  -- Proof comment: after normalizing the whole `n`-step law to `δ_{s2}`, the singleton mass at
  -- `s1` vanishes immediately.
  rw [figure17_1_absorbingState_pow_dirac]
  simp

/-- Every power of the the eight-state chain kernel started in the closed class
`{s6, s7, s8}` assigns zero mass to the states outside that class. -/
private theorem figure17_1_closedClass_pow_outside_eq_zero
    {y : State} (hy : y = s6 ∨ y = s7 ∨ y = s8) (n : ℕ) :
    (((discreteMatrixKernel transitionMatrix ^ n) y)
      ({s1} : Set State)) = 0 ∧
      (((discreteMatrixKernel transitionMatrix ^ n) y)
        ({s2} : Set State)) = 0 ∧
      (((discreteMatrixKernel transitionMatrix ^ n) y)
        ({s3} : Set State)) = 0 ∧
      (((discreteMatrixKernel transitionMatrix ^ n) y)
        ({s4} : Set State)) = 0 ∧
      (((discreteMatrixKernel transitionMatrix ^ n) y)
        ({s5} : Set State)) = 0 := by
  induction n with
  | zero =>
      -- Proof comment: the zero-step kernel is the identity, and none of `s6`, `s7`, `s8`
      -- equals an outside state.
      rcases hy with rfl | rfl | rfl
      all_goals
        repeat' constructor
        all_goals
          change (Kernel.id _) _ = _
          rw [Kernel.id_apply]
          simp
  | succ n hn =>
      rcases hn with ⟨hs1, hs2, hs3, hs4, hs5⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · -- Proof comment: no one-step successor of any state in the eight-state chain lands in `s1`.
        rw [Kernel.pow_succ_apply_eq_lintegral _ n y (measurableSet_singleton s1)]
        simp_rw [discreteMatrixKernel_apply_singleton]
        rw [MeasureTheory.lintegral_fintype]
        refine Finset.sum_eq_zero ?_
        intro i hi
        fin_cases i <;> simp [transitionMatrix]
      · -- Proof comment: the closed class has no one-step transition into the absorbing state
        -- `s2`.
        rw [Kernel.pow_succ_apply_eq_lintegral _ n y (measurableSet_singleton s2)]
        simp_rw [discreteMatrixKernel_apply_singleton]
        rw [MeasureTheory.lintegral_fintype]
        refine Finset.sum_eq_zero ?_
        intro i hi
        fin_cases i <;> simp [transitionMatrix, hs1, hs2]
      · -- Proof comment: the only predecessors of `s3` are `s1`, `s4`, and `s5`, which already
        -- have zero `n`-step mass by the induction hypothesis.
        rw [Kernel.pow_succ_apply_eq_lintegral _ n y (measurableSet_singleton s3)]
        simp_rw [discreteMatrixKernel_apply_singleton]
        rw [MeasureTheory.lintegral_fintype]
        refine Finset.sum_eq_zero ?_
        intro i hi
        fin_cases i <;> simp [transitionMatrix, hs1, hs4, hs5]
      · -- Proof comment: the only predecessors of `s4` are `s1` and `s3`, both outside the
        -- closed class.
        rw [Kernel.pow_succ_apply_eq_lintegral _ n y (measurableSet_singleton s4)]
        simp_rw [discreteMatrixKernel_apply_singleton]
        rw [MeasureTheory.lintegral_fintype]
        refine Finset.sum_eq_zero ?_
        intro i hi
        fin_cases i <;> simp [transitionMatrix, hs1, hs3]
      · -- Proof comment: the only predecessors of `s5` are `s3` and `s4`, which already carry
        -- zero mass after `n` steps.
        rw [Kernel.pow_succ_apply_eq_lintegral _ n y (measurableSet_singleton s5)]
        simp_rw [discreteMatrixKernel_apply_singleton]
        rw [MeasureTheory.lintegral_fintype]
        refine Finset.sum_eq_zero ?_
        intro i hi
        fin_cases i <;> simp [transitionMatrix, hs3, hs4]

/-- The closed class `{s6, s7, s8}` never reaches the transient states
`s3`, `s4`, or `s5` at any deterministic time. -/
private theorem figure17_1_closedClass_pow_singleton_eq_zero
    {y x : State} (hy : y = s6 ∨ y = s7 ∨ y = s8)
    (hx : x = s3 ∨ x = s4 ∨ x = s5) (n : ℕ) :
    (((discreteMatrixKernel transitionMatrix ^ n) y)
      ({x} : Set State)) = 0 := by
  -- Proof comment: the stronger closed-class support lemma already records that every outside
  -- singleton has zero mass.
  rcases figure17_1_closedClass_pow_outside_eq_zero hy n with ⟨_, _, hs3, hs4, hs5⟩
  rcases hx with rfl | rfl | rfl
  · exact hs3
  · exact hs4
  · exact hs5

/-- In any realization of the eight-state matrix powers, states `s1`, `s3`, `s4`, and `s5` are transient. -/
theorem transient_s1_s3_s4_s5 :
    {x | x = s1 ∨ x = s3 ∨ x = s4 ∨ x = s5} ⊆ {x | IsTransientState P X x} := by
  intro x hx
  rcases hx with rfl | rfl | rfl | rfl
  · let A : Set Ω := {ω | X 1 ω = s2}
    have hA_pos : 0 < (P s1 : Measure Ω).real A := by
      -- Proof comment: the one-step jump `s1 → s2` has probability `1 / 2`.
      rw [figure17_1_timeOne_stateEvent_real (P := P) (X := X) s1 s2]
      norm_num [A, transitionMatrix]
    have hSliceZero :
        ∀ m : ℕ, (P s1 : Measure Ω).real (A ∩ {ω | X (m + 1) ω = s1}) = 0 := by
      intro m
      have hA_meas : MeasurableSet[generatedFiltrationSpace X 1] A := by
        simpa [A] using
          figure17_1_measurableSet_mem_of_le_generatedFiltration
            (X := X) (j := 1) (n := 1) le_rfl ({s2} : Set State)
      have hA_sub : A ⊆ {ω | X 1 ω = s2} := by
        intro ω hω
        exact hω
      -- Proof comment: after the first-step slice `X 1 = s2`, every later mass at `s1`
      -- vanishes because `s2` is absorbing.
      simpa [Measure.real_def, ENNReal.toReal_mul, A, Nat.add_comm, figure17_1_state2_pow_singleton_eq_zero (n := m)] using
        congrArg ENNReal.toReal (measure_inter_futureState_eq_mul
            (κ := fun k : ℕ ↦ discreteMatrixKernel transitionMatrix ^ k)
            (P := P) (X := X) (x := s1) (y := s2) (z := s1) (n := 1) (m := m)
            hA_meas hA_sub)
    have hA_hit_zero :
        (P s1 : Measure Ω).real (A ∩ {ω | ∃ n : ℕ, 0 < n ∧ X n ω = s1}) = 0 := by
      have hUnion :
          A ∩ {ω | ∃ n : ℕ, 0 < n ∧ X n ω = s1} =
            ⋃ m : ℕ, A ∩ {ω | X (m + 1) ω = s1} := by
        ext ω
        constructor
        · intro hω
          rcases hω.2 with ⟨n, hn, hnω⟩
          cases n with
          | zero =>
              cases Nat.lt_asymm hn hn
          | succ m =>
              refine Set.mem_iUnion.2 ⟨m, ?_⟩
              simpa [Nat.succ_eq_add_one] using ⟨hω.1, hnω⟩
        · intro hω
          rcases Set.mem_iUnion.1 hω with ⟨m, hmω⟩
          exact ⟨hmω.1, ⟨m + 1, Nat.succ_pos _, by simpa [Nat.succ_eq_add_one] using hmω.2⟩⟩
      -- Proof comment: the return event is the countable union of those later singleton slices.
      simpa [hUnion] using
        figure17_1_measureReal_iUnion_null
          (μ := (P s1 : Measure Ω)) (A := fun m : ℕ ↦ A ∩ {ω | X (m + 1) ω = s1}) hSliceZero
    exact figure17_1_transient_of_escapeEvent (P := P) (X := X) s1 hA_pos hA_hit_zero
  · let B : Set Ω := {ω | X 1 ω = s5} ∩ {ω | X 2 ω = s6}
    have hStep1 :
        (P s3 : Measure Ω).real {ω | X 1 ω = s5} = 1 / 2 := by
      -- Proof comment: the branch `s3 → s5` has probability `1 / 2`.
      simpa [transitionMatrix] using
        figure17_1_timeOne_stateEvent_real (P := P) (X := X) s3 s5
    have hSlice1_meas : MeasurableSet[generatedFiltrationSpace X 1] {ω | X 1 ω = s5} := by
      simpa using
        figure17_1_measurableSet_mem_of_le_generatedFiltration
          (X := X) (j := 1) (n := 1) le_rfl ({s5} : Set State)
    have hSlice1_sub : {ω | X 1 ω = s5} ⊆ {ω | X 1 ω = s5} := by intro ω hω; exact hω
    have hB_eq :
        (P s3 : Measure Ω).real B =
          (transitionMatrix s5 s6).toReal * (P s3 : Measure Ω).real {ω | X 1 ω = s5} := by
      -- Proof comment: condition on the first jump to `s5`, then use the one-step mass
      -- `s5 → s6 = 1 / 4`.
      calc
        (P s3 : Measure Ω).real B =
            ((((discreteMatrixKernel transitionMatrix ^ 1) s5)
              ({s6} : Set State)).toReal) *
              (P s3 : Measure Ω).real {ω | X 1 ω = s5} := by
              simpa [Measure.real_def, ENNReal.toReal_mul, B] using
                congrArg ENNReal.toReal (measure_inter_futureState_eq_mul
                    (κ := fun k : ℕ ↦ discreteMatrixKernel transitionMatrix ^ k)
                    (P := P) (X := X) (x := s3) (y := s5) (z := s6) (n := 1) (m := 1)
                    hSlice1_meas hSlice1_sub)
        _ = (transitionMatrix s5 s6).toReal * (P s3 : Measure Ω).real {ω | X 1 ω = s5} := by
              rw [pow_one, discreteMatrixKernel_apply_singleton]
    have hB_pos : 0 < (P s3 : Measure Ω).real B := by
      rw [hB_eq, hStep1]
      norm_num [transitionMatrix]
    have hB_meas : MeasurableSet[generatedFiltrationSpace X 2] B := by
      have h15 : MeasurableSet[generatedFiltrationSpace X 2] {ω | X 1 ω = s5} := by
        simpa using
          figure17_1_measurableSet_mem_of_le_generatedFiltration
            (X := X) (j := 1) (n := 2) (by omega) ({s5} : Set State)
      have h26 : MeasurableSet[generatedFiltrationSpace X 2] {ω | X 2 ω = s6} := by
        simpa using
          figure17_1_measurableSet_mem_of_le_generatedFiltration
            (X := X) (j := 2) (n := 2) le_rfl ({s6} : Set State)
      simpa [B] using h15.inter h26
    have hB_sub : B ⊆ {ω | X 2 ω = s6} := by
      intro ω hω
      exact hω.2
    have hTailZero :
        ∀ m : ℕ, (P s3 : Measure Ω).real (B ∩ {ω | X (m + 2) ω = s3}) = 0 := by
      intro m
      -- Proof comment: once the path has reached `s6` at time `2`, the closed class
      -- `{s6, s7, s8}` excludes every later visit to `s3`.
      simpa [Measure.real_def, ENNReal.toReal_mul, B, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc,
        figure17_1_closedClass_pow_singleton_eq_zero
          (hy := Or.inl rfl) (hx := Or.inl rfl) (n := m)] using
        congrArg ENNReal.toReal (measure_inter_futureState_eq_mul
            (κ := fun k : ℕ ↦ discreteMatrixKernel transitionMatrix ^ k)
            (P := P) (X := X) (x := s3) (y := s6) (z := s3) (n := 2) (m := m)
            hB_meas hB_sub)
    have hB_hit_zero :
        (P s3 : Measure Ω).real (B ∩ {ω | ∃ n : ℕ, 0 < n ∧ X n ω = s3}) = 0 := by
      have hTailUnionZero :
          (P s3 : Measure Ω).real (⋃ m : ℕ, B ∩ {ω | X (m + 2) ω = s3}) = 0 := by
        simpa using
          figure17_1_measureReal_iUnion_null
            (μ := (P s3 : Measure Ω)) (A := fun m : ℕ ↦ B ∩ {ω | X (m + 2) ω = s3}) hTailZero
      have hFirstZero : (P s3 : Measure Ω).real (B ∩ {ω | X 1 ω = s3}) = 0 := by
        have hEmpty : B ∩ {ω | X 1 ω = s3} = (∅ : Set Ω) := by
          ext ω
          constructor
          · intro hω
            rcases hω with ⟨⟨h15, _h26⟩, h13⟩
            have : s5 = s3 := h15.symm.trans h13
            cases this
          · intro hω
            cases hω
        simp [hEmpty]
      have hUnion :
          B ∩ {ω | ∃ n : ℕ, 0 < n ∧ X n ω = s3} =
            (B ∩ {ω | X 1 ω = s3}) ∪ ⋃ m : ℕ, B ∩ {ω | X (m + 2) ω = s3} := by
        ext ω
        constructor
        · intro hω
          rcases hω.2 with ⟨n, hn, hnω⟩
          cases n with
          | zero =>
              cases Nat.lt_asymm hn hn
          | succ n =>
              cases n with
              | zero =>
                  exact Or.inl <| by simpa [B] using ⟨hω.1, hnω⟩
              | succ m =>
                  refine Or.inr <| Set.mem_iUnion.2 ?_
                  refine ⟨m, ?_⟩
                  simpa [Nat.succ_eq_add_one, Nat.add_assoc, B] using ⟨hω.1, hnω⟩
        · intro hω
          rcases hω with hω | hω
          · exact ⟨hω.1, ⟨1, by norm_num, hω.2⟩⟩
          · rcases Set.mem_iUnion.1 hω with ⟨m, hmω⟩
            exact ⟨hmω.1, ⟨m + 2, by omega, by simpa using hmω.2⟩⟩
      have hUpper :
          (P s3 : Measure Ω).real
              ((B ∩ {ω | X 1 ω = s3}) ∪ ⋃ m : ℕ, B ∩ {ω | X (m + 2) ω = s3}) ≤ 0 := by
        simpa [hFirstZero, hTailUnionZero] using
          (measureReal_union_le (μ := (P s3 : Measure Ω))
            (B ∩ {ω | X 1 ω = s3}) (⋃ m : ℕ, B ∩ {ω | X (m + 2) ω = s3}))
      rw [hUnion]
      exact le_antisymm hUpper measureReal_nonneg
    exact figure17_1_transient_of_escapeEvent (P := P) (X := X) s3 hB_pos hB_hit_zero
  · let B : Set Ω := {ω | X 1 ω = s5} ∩ {ω | X 2 ω = s6}
    have hStep1 :
        (P s4 : Measure Ω).real {ω | X 1 ω = s5} = 1 / 2 := by
      -- Proof comment: the branch `s4 → s5` also has probability `1 / 2`.
      simpa [transitionMatrix] using
        figure17_1_timeOne_stateEvent_real (P := P) (X := X) s4 s5
    have hSlice1_meas : MeasurableSet[generatedFiltrationSpace X 1] {ω | X 1 ω = s5} := by
      simpa using
        figure17_1_measurableSet_mem_of_le_generatedFiltration
          (X := X) (j := 1) (n := 1) le_rfl ({s5} : Set State)
    have hSlice1_sub : {ω | X 1 ω = s5} ⊆ {ω | X 1 ω = s5} := by intro ω hω; exact hω
    have hB_eq :
        (P s4 : Measure Ω).real B =
          (transitionMatrix s5 s6).toReal * (P s4 : Measure Ω).real {ω | X 1 ω = s5} := by
      -- Proof comment: after the first jump to `s5`, the same `s5 → s6` branch provides the
      -- escape cylinder.
      calc
        (P s4 : Measure Ω).real B =
            ((((discreteMatrixKernel transitionMatrix ^ 1) s5)
              ({s6} : Set State)).toReal) *
              (P s4 : Measure Ω).real {ω | X 1 ω = s5} := by
              simpa [Measure.real_def, ENNReal.toReal_mul, B] using
                congrArg ENNReal.toReal (measure_inter_futureState_eq_mul
                    (κ := fun k : ℕ ↦ discreteMatrixKernel transitionMatrix ^ k)
                    (P := P) (X := X) (x := s4) (y := s5) (z := s6) (n := 1) (m := 1)
                    hSlice1_meas hSlice1_sub)
        _ = (transitionMatrix s5 s6).toReal * (P s4 : Measure Ω).real {ω | X 1 ω = s5} := by
              rw [pow_one, discreteMatrixKernel_apply_singleton]
    have hB_pos : 0 < (P s4 : Measure Ω).real B := by
      rw [hB_eq, hStep1]
      norm_num [transitionMatrix]
    have hB_meas : MeasurableSet[generatedFiltrationSpace X 2] B := by
      have h15 : MeasurableSet[generatedFiltrationSpace X 2] {ω | X 1 ω = s5} := by
        simpa using
          figure17_1_measurableSet_mem_of_le_generatedFiltration
            (X := X) (j := 1) (n := 2) (by omega) ({s5} : Set State)
      have h26 : MeasurableSet[generatedFiltrationSpace X 2] {ω | X 2 ω = s6} := by
        simpa using
          figure17_1_measurableSet_mem_of_le_generatedFiltration
            (X := X) (j := 2) (n := 2) le_rfl ({s6} : Set State)
      simpa [B] using h15.inter h26
    have hB_sub : B ⊆ {ω | X 2 ω = s6} := by
      intro ω hω
      exact hω.2
    have hTailZero :
        ∀ m : ℕ, (P s4 : Measure Ω).real (B ∩ {ω | X (m + 2) ω = s4}) = 0 := by
      intro m
      -- Proof comment: the same closed-class argument now kills all later visits to `s4`.
      simpa [Measure.real_def, ENNReal.toReal_mul, B, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc,
        figure17_1_closedClass_pow_singleton_eq_zero
          (hy := Or.inl rfl) (hx := Or.inr <| Or.inl rfl) (n := m)] using
        congrArg ENNReal.toReal (measure_inter_futureState_eq_mul
            (κ := fun k : ℕ ↦ discreteMatrixKernel transitionMatrix ^ k)
            (P := P) (X := X) (x := s4) (y := s6) (z := s4) (n := 2) (m := m)
            hB_meas hB_sub)
    have hB_hit_zero :
        (P s4 : Measure Ω).real (B ∩ {ω | ∃ n : ℕ, 0 < n ∧ X n ω = s4}) = 0 := by
      have hTailUnionZero :
          (P s4 : Measure Ω).real (⋃ m : ℕ, B ∩ {ω | X (m + 2) ω = s4}) = 0 := by
        simpa using
          figure17_1_measureReal_iUnion_null
            (μ := (P s4 : Measure Ω)) (A := fun m : ℕ ↦ B ∩ {ω | X (m + 2) ω = s4}) hTailZero
      have hFirstZero : (P s4 : Measure Ω).real (B ∩ {ω | X 1 ω = s4}) = 0 := by
        have hEmpty : B ∩ {ω | X 1 ω = s4} = (∅ : Set Ω) := by
          ext ω
          constructor
          · intro hω
            rcases hω with ⟨⟨h15, _h26⟩, h14⟩
            have : s5 = s4 := h15.symm.trans h14
            cases this
          · intro hω
            cases hω
        simp [hEmpty]
      have hUnion :
          B ∩ {ω | ∃ n : ℕ, 0 < n ∧ X n ω = s4} =
            (B ∩ {ω | X 1 ω = s4}) ∪ ⋃ m : ℕ, B ∩ {ω | X (m + 2) ω = s4} := by
        ext ω
        constructor
        · intro hω
          rcases hω.2 with ⟨n, hn, hnω⟩
          cases n with
          | zero =>
              cases Nat.lt_asymm hn hn
          | succ n =>
              cases n with
              | zero =>
                  exact Or.inl <| by simpa [B] using ⟨hω.1, hnω⟩
              | succ m =>
                  refine Or.inr <| Set.mem_iUnion.2 ?_
                  refine ⟨m, ?_⟩
                  simpa [Nat.succ_eq_add_one, Nat.add_assoc, B] using ⟨hω.1, hnω⟩
        · intro hω
          rcases hω with hω | hω
          · exact ⟨hω.1, ⟨1, by norm_num, hω.2⟩⟩
          · rcases Set.mem_iUnion.1 hω with ⟨m, hmω⟩
            exact ⟨hmω.1, ⟨m + 2, by omega, by simpa using hmω.2⟩⟩
      have hUpper :
          (P s4 : Measure Ω).real
              ((B ∩ {ω | X 1 ω = s4}) ∪ ⋃ m : ℕ, B ∩ {ω | X (m + 2) ω = s4}) ≤ 0 := by
        simpa [hFirstZero, hTailUnionZero] using
          (measureReal_union_le (μ := (P s4 : Measure Ω))
            (B ∩ {ω | X 1 ω = s4}) (⋃ m : ℕ, B ∩ {ω | X (m + 2) ω = s4}))
      rw [hUnion]
      exact le_antisymm hUpper measureReal_nonneg
    exact figure17_1_transient_of_escapeEvent (P := P) (X := X) s4 hB_pos hB_hit_zero
  · let A : Set Ω := {ω | X 1 ω = s6}
    have hA_pos : 0 < (P s5 : Measure Ω).real A := by
      -- Proof comment: the direct jump `s5 → s6` has probability `1 / 4`.
      rw [figure17_1_timeOne_stateEvent_real (P := P) (X := X) s5 s6]
      norm_num [A, transitionMatrix]
    have hSliceZero :
        ∀ m : ℕ, (P s5 : Measure Ω).real (A ∩ {ω | X (m + 1) ω = s5}) = 0 := by
      intro m
      have hA_meas : MeasurableSet[generatedFiltrationSpace X 1] A := by
        simpa [A] using
          figure17_1_measurableSet_mem_of_le_generatedFiltration
            (X := X) (j := 1) (n := 1) le_rfl ({s6} : Set State)
      have hA_sub : A ⊆ {ω | X 1 ω = s6} := by
        intro ω hω
        exact hω
      -- Proof comment: after the first-step slice `X 1 = s6`, the chain stays in the closed
      -- class and can never hit `s5` again.
      simpa [Measure.real_def, ENNReal.toReal_mul, A, Nat.add_comm,
        figure17_1_closedClass_pow_singleton_eq_zero
          (hy := Or.inl rfl) (hx := Or.inr <| Or.inr rfl) (n := m)] using
        congrArg ENNReal.toReal (measure_inter_futureState_eq_mul
            (κ := fun k : ℕ ↦ discreteMatrixKernel transitionMatrix ^ k)
            (P := P) (X := X) (x := s5) (y := s6) (z := s5) (n := 1) (m := m)
            hA_meas hA_sub)
    have hA_hit_zero :
        (P s5 : Measure Ω).real (A ∩ {ω | ∃ n : ℕ, 0 < n ∧ X n ω = s5}) = 0 := by
      have hUnion :
          A ∩ {ω | ∃ n : ℕ, 0 < n ∧ X n ω = s5} =
            ⋃ m : ℕ, A ∩ {ω | X (m + 1) ω = s5} := by
        ext ω
        constructor
        · intro hω
          rcases hω.2 with ⟨n, hn, hnω⟩
          cases n with
          | zero =>
              cases Nat.lt_asymm hn hn
          | succ m =>
              refine Set.mem_iUnion.2 ⟨m, ?_⟩
              simpa [Nat.succ_eq_add_one] using ⟨hω.1, hnω⟩
        · intro hω
          rcases Set.mem_iUnion.1 hω with ⟨m, hmω⟩
          exact ⟨hmω.1, ⟨m + 1, Nat.succ_pos _, by simpa [Nat.succ_eq_add_one] using hmω.2⟩⟩
      simpa [hUnion] using
        figure17_1_measureReal_iUnion_null
          (μ := (P s5 : Measure Ω)) (A := fun m : ℕ ↦ A ∩ {ω | X (m + 1) ω = s5}) hSliceZero
    exact figure17_1_transient_of_escapeEvent (P := P) (X := X) s5 hA_pos hA_hit_zero

/-- The invariant distribution supported on the closed class gives positive mass to each of
`s6`, `s7`, and `s8`, so these states have finite mean return times. -/
private theorem figure17_1_closedClassStates_positiveRecurrent_owner :
    ProbabilityTheory.IsPositiveRecurrentState P X s6 ∧
      ProbabilityTheory.IsPositiveRecurrentState P X s7 ∧
      ProbabilityTheory.IsPositiveRecurrentState P X s8 := by
  let t : Set.Icc (0 : ENNReal) 1 := ⟨0, by simp⟩
  have hπinv :
      Kernel.Invariant ((fun n : ℕ ↦ discreteMatrixKernel transitionMatrix ^ n) 1)
        (invariantDistribution t : Measure State) := by
    simpa [pow_one] using invariantDistribution_isInvariant t
  refine ⟨?_, ?_, ?_⟩
  · exact ProbabilityTheory.posRecurrent_of_invariantMass_pos
      (κ := fun n : ℕ ↦ discreteMatrixKernel transitionMatrix ^ n)
      (P := P) (X := X) (π := invariantDistribution t) (y := s6)
      hπinv (by
        rw [invariantDistribution_apply_singleton]
        norm_num [invariantWeights, t])
  · exact ProbabilityTheory.posRecurrent_of_invariantMass_pos
      (κ := fun n : ℕ ↦ discreteMatrixKernel transitionMatrix ^ n)
      (P := P) (X := X) (π := invariantDistribution t) (y := s7)
      hπinv (by
        rw [invariantDistribution_apply_singleton]
        norm_num [invariantWeights, t])
  · exact ProbabilityTheory.posRecurrent_of_invariantMass_pos
      (κ := fun n : ℕ ↦ discreteMatrixKernel transitionMatrix ^ n)
      (P := P) (X := X) (π := invariantDistribution t) (y := s8)
      hπinv (by
        rw [invariantDistribution_apply_singleton]
        norm_num [invariantWeights, t])

/-- The return-cycle occupation measure rooted in the closed class
`{s6, s7, s8}` assigns zero mass to every outside singleton. -/
private theorem figure17_1_returnCycleOccupationMeasure_closedClass_outside_eq_zero
    {x y : State} (hx : x = s6 ∨ x = s7 ∨ x = s8)
    (hy : y = s1 ∨ y = s2 ∨ y = s3 ∨ y = s4 ∨ y = s5) :
    returnCycleOccupationMeasure P X x ({y} : Set State) = 0 := by
  let hReal :
      ProbabilityTheory.IsMarkovProcessRealization
        (fun n : ℕ ↦ discreteMatrixKernel transitionMatrix ^ n) P X := inferInstance
  rw [returnCycleOccupationMeasure_apply_singleton, returnCycleOccupationMass]
  refine ENNReal.tsum_eq_zero.2 ?_
  intro n
  have hsubset :
      {ω | X n ω = y ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω} ⊆ {ω | X n ω = y} := by
    intro ω hω
    exact hω.1
  have hslice :
      (P x : Measure Ω) {ω | X n ω = y} =
        ((discreteMatrixKernel transitionMatrix ^ n) x) ({y} : Set State) := by
    have hpreimage : {ω | X n ω = y} = X n ⁻¹' ({y} : Set State) := by
      ext ω
      simp
    rw [hpreimage, ← Measure.map_apply (hReal.measurable_process n) (measurableSet_singleton y)]
    rw [hReal.transition_eq x n]
  have hzeroKernel :
      ((discreteMatrixKernel transitionMatrix ^ n) x) ({y} : Set State) = 0 := by
    rcases figure17_1_closedClass_pow_outside_eq_zero hx n with ⟨hs1, hs2, hs3, hs4, hs5⟩
    rcases hy with rfl | rfl | rfl | rfl | rfl
    · exact hs1
    · exact hs2
    · exact hs3
    · exact hs4
    · exact hs5
  exact le_antisymm
    (calc
      (P x : Measure Ω) {ω | X n ω = y ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω}
          ≤ (P x : Measure Ω) {ω | X n ω = y} := measure_mono hsubset
      _ = 0 := by rw [hslice, hzeroKernel])
    bot_le

/-- The expected first return time at state `6` is `17 / 4`. -/
private theorem figure17_1_expectedFirstReturnTime_s6 :
    expectedFirstReturnTime P X s6 = (17 : ENNReal) / 4 := by
  let ν : Measure State := returnCycleOccupationMeasure P X s6
  rcases figure17_1_closedClassStates_positiveRecurrent_owner (P := P) (X := X) with
    ⟨hs6_posrec, _, _⟩
  have hs6_rec : IsRecurrentState P X s6 :=
    positiveRecurrentState_isRecurrentState
      (κ := fun n : ℕ ↦ discreteMatrixKernel transitionMatrix ^ n) s6 hs6_posrec
  have hνinv :
      Kernel.Invariant (discreteMatrixKernel transitionMatrix)
        ν := by
    simpa [pow_one] using
      (recurrentState_returnCycleOccupationMeasure_comp_eq
        (κ := fun n : ℕ ↦ discreteMatrixKernel transitionMatrix ^ n)
        (P := P) (X := X) hs6_rec)
  have hνuniv_lt_top : (ν Set.univ) < ⊤ := by
    rw [returnCycleOccupationMeasure_univ_eq_expectedFirstReturnTime
      (κ := fun n : ℕ ↦ discreteMatrixKernel transitionMatrix ^ n) (P := P) (X := X) s6]
    exact hs6_posrec
  have hνs7_lt_top : (ν ({s7} : Set State)) < ⊤ := by
    exact lt_of_le_of_lt (measure_mono (by simp)) hνuniv_lt_top
  have hνs8_lt_top : (ν ({s8} : Set State)) < ⊤ := by
    exact lt_of_le_of_lt (measure_mono (by simp)) hνuniv_lt_top
  have hνself :
      ν ({s6} : Set State) = 1 :=
    returnCycleOccupationMeasure_apply_singleton_self
      (κ := fun n : ℕ ↦ discreteMatrixKernel transitionMatrix ^ n) (P := P) (X := X) s6
  have hνs1 :
      ν ({s1} : Set State) = 0 :=
    figure17_1_returnCycleOccupationMeasure_closedClass_outside_eq_zero
      (P := P) (X := X) (hx := Or.inl rfl) (hy := Or.inl rfl)
  have hνs2 :
      ν ({s2} : Set State) = 0 :=
    figure17_1_returnCycleOccupationMeasure_closedClass_outside_eq_zero
      (P := P) (X := X) (hx := Or.inl rfl) (hy := Or.inr <| Or.inl rfl)
  have hνs3 :
      ν ({s3} : Set State) = 0 :=
    figure17_1_returnCycleOccupationMeasure_closedClass_outside_eq_zero
      (P := P) (X := X) (hx := Or.inl rfl) (hy := Or.inr <| Or.inr <| Or.inl rfl)
  have hνs4 :
      ν ({s4} : Set State) = 0 :=
    figure17_1_returnCycleOccupationMeasure_closedClass_outside_eq_zero
      (P := P) (X := X) (hx := Or.inl rfl) (hy := Or.inr <| Or.inr <| Or.inr <| Or.inl rfl)
  have hνs5 :
      ν ({s5} : Set State) = 0 :=
    figure17_1_returnCycleOccupationMeasure_closedClass_outside_eq_zero
      (P := P) (X := X) (hx := Or.inl rfl) (hy := Or.inr <| Or.inr <| Or.inr <| Or.inr rfl)
  have hs7balance := (discreteMatrixKernel_invariant_iff transitionMatrix
    ν).mp hνinv s7
  have hs8balance := (discreteMatrixKernel_invariant_iff transitionMatrix
    ν).mp hνinv s8
  have hs7eq :
      ((ν ({s6} : Set State)) * (1 / 4 : ℝ≥0∞)) +
          ((ν ({s8} : Set State)) * (1 / 2 : ℝ≥0∞)) =
        ν ({s7} : Set State) := by
    have hsupport :
        ∀ y ∉ ({s6, s8} : Finset State),
          (ν ({y} : Set State)) *
            transitionMatrix y s7 = 0 := by
      intro y hy
      fin_cases y <;> simp [transitionMatrix, hνs1, hνs2, hνs3, hνs4, hνs5] at hy ⊢
    rw [tsum_eq_sum hsupport] at hs7balance
    simpa [Finset.sum_insert, transitionMatrix] using hs7balance
  have hs8eq :
      ((ν ({s6} : Set State)) * (3 / 4 : ℝ≥0∞)) +
          ((ν ({s7} : Set State)) * (1 : ℝ≥0∞)) =
        ν ({s8} : Set State) := by
    have hsupport :
        ∀ y ∉ ({s6, s7} : Finset State),
          (ν ({y} : Set State)) *
            transitionMatrix y s8 = 0 := by
      intro y hy
      fin_cases y <;> simp [transitionMatrix, hνs1, hνs2, hνs3, hνs4, hνs5] at hy ⊢
    rw [tsum_eq_sum hsupport] at hs8balance
    simpa [Finset.sum_insert, transitionMatrix] using hs8balance
  have hs7real := congrArg ENNReal.toReal hs7eq
  have hs8real := congrArg ENNReal.toReal hs8eq
  have hνself_real :
      (ν ({s6} : Set State)).toReal = 1 := by
    simp [hνself]
  have hs6quarter_ne_top :
      (ν ({s6} : Set State)) *
        (1 / 4 : ℝ≥0∞) ≠ ∞ := by
    rw [hνself]
    exact ENNReal.mul_ne_top (by simp) (ENNReal.div_ne_top (by norm_num) (by norm_num))
  have hs6threeQuarter_ne_top :
      (ν ({s6} : Set State)) *
        (3 / 4 : ℝ≥0∞) ≠ ∞ := by
    rw [hνself]
    exact ENNReal.mul_ne_top (by simp) (ENNReal.div_ne_top (by norm_num) (by norm_num))
  have hs8half_ne_top :
      (ν ({s8} : Set State)) *
        (1 / 2 : ℝ≥0∞) ≠ ∞ := by
    exact ENNReal.mul_ne_top hνs8_lt_top.ne (ENNReal.div_ne_top (by norm_num) (by norm_num))
  have hs7one_ne_top :
      (ν ({s7} : Set State)) *
        (1 : ℝ≥0∞) ≠ ∞ := by
    exact ENNReal.mul_ne_top hνs7_lt_top.ne (by simp)
  rw [ENNReal.toReal_add hs6quarter_ne_top hs8half_ne_top, ENNReal.toReal_mul,
    ENNReal.toReal_mul, hνself_real] at hs7real
  rw [ENNReal.toReal_add hs6threeQuarter_ne_top hs7one_ne_top, ENNReal.toReal_mul,
    ENNReal.toReal_mul, hνself_real] at hs8real
  norm_num at hs7real hs8real
  have hs7mass_real :
      (ν ({s7} : Set State)).toReal = 5 / 4 := by
    linarith
  have hs8mass_real :
      (ν ({s8} : Set State)).toReal = 2 := by
    linarith
  have hs7mass :
      ν ({s7} : Set State) = (5 : ℝ≥0∞) / 4 := by
    exact (ENNReal.toReal_eq_toReal_iff' hνs7_lt_top.ne (ENNReal.div_ne_top (by norm_num) (by norm_num))).1
      (by simpa [ENNReal.toReal_div] using hs7mass_real)
  have hs8mass :
      ν ({s8} : Set State) = 2 := by
    exact (ENNReal.toReal_eq_toReal_iff' hνs8_lt_top.ne (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).1
      (by simpa using hs8mass_real)
  have huniv :
      ν Set.univ = (17 : ℝ≥0∞) / 4 := by
    have hunivSet :
        (Set.univ : Set State) = ({s1, s2, s3, s4, s5, s6, s7, s8} : Set State) := by
      ext x
      fin_cases x <;> simp
    have hunivFinsetSet :
        ({s1, s2, s3, s4, s5, s6, s7, s8} : Set State) =
          (({s1, s2, s3, s4, s5, s6, s7, s8} : Finset State) : Set State) := by
      ext x
      fin_cases x <;> simp
    calc
      ν Set.univ =
          ν
            (({s1, s2, s3, s4, s5, s6, s7, s8} : Finset State) : Set State) := by
              rw [hunivSet, hunivFinsetSet]
      _ =
          Finset.sum ({s1, s2, s3, s4, s5, s6, s7, s8} : Finset State) fun x ↦
            ν ({x} : Set State) := by
              simpa using
                (sum_measure_singleton
                  (μ := ν)
                  (s := ({s1, s2, s3, s4, s5, s6, s7, s8} : Finset State))).symm
      _ = (17 : ℝ≥0∞) / 4 := by
            have hclosed :
                ν ({s6, s7, s8} : Set State) =
                  ν ({s6} : Set State) +
                    ν ({s7} : Set State) +
                    ν ({s8} : Set State) := by
              simpa [add_assoc] using
                (sum_measure_singleton
                  (μ := ν)
                  (s := ({s6, s7, s8} : Finset State))).symm
            have hsum :
                (Finset.sum ({s1, s2, s3, s4, s5, s6, s7, s8} : Finset State)
                  (fun x ↦ ν ({x} : Set State))) =
                    ν ({s6, s7, s8} : Set State) := by
              simpa [hνs1, hνs2, hνs3, hνs4, hνs5, add_assoc, add_left_comm, add_comm] using
                hclosed.symm
            rw [hsum, hclosed, hνself, hs7mass, hs8mass]
            have hfiveQuarters_ne_top : ((5 : ENNReal) / 4) ≠ ⊤ := by
              exact ENNReal.div_ne_top (by simp) (by norm_num)
            have hleft_mid_ne_top : ((1 : ENNReal) + (5 : ENNReal) / 4) ≠ ⊤ := by
              simp [hfiveQuarters_ne_top]
            have hleft_ne_top : ((1 : ENNReal) + (5 : ENNReal) / 4 + 2) ≠ ⊤ := by
              simp [hleft_mid_ne_top]
            have hright_ne_top : ((17 : ENNReal) / 4) ≠ ⊤ := by
              exact ENNReal.div_ne_top (by simp) (by norm_num)
            refine (ENNReal.toReal_eq_toReal_iff' hleft_ne_top hright_ne_top).mp ?_
            rw [ENNReal.toReal_add hleft_mid_ne_top (by simp),
              ENNReal.toReal_add (by simp) hfiveQuarters_ne_top,
              ENNReal.toReal_div, ENNReal.toReal_div]
            norm_num
  calc
    expectedFirstReturnTime P X s6 = ν Set.univ := by
      symm
      exact returnCycleOccupationMeasure_univ_eq_expectedFirstReturnTime
        (κ := fun n : ℕ ↦ discreteMatrixKernel transitionMatrix ^ n) (P := P) (X := X) s6
    _ = (17 : ENNReal) / 4 := huniv

/-- The expected first return time at state `7` is `17 / 5`. -/
private theorem figure17_1_expectedFirstReturnTime_s7 :
    expectedFirstReturnTime P X s7 = (17 : ENNReal) / 5 := by
  let ν : Measure State := returnCycleOccupationMeasure P X s7
  rcases figure17_1_closedClassStates_positiveRecurrent_owner (P := P) (X := X) with
    ⟨_, hs7_posrec, _⟩
  have hs7_rec : IsRecurrentState P X s7 :=
    positiveRecurrentState_isRecurrentState
      (κ := fun n : ℕ ↦ discreteMatrixKernel transitionMatrix ^ n) s7 hs7_posrec
  have hνinv :
      Kernel.Invariant (discreteMatrixKernel transitionMatrix)
        ν := by
    simpa [pow_one] using
      (recurrentState_returnCycleOccupationMeasure_comp_eq
        (κ := fun n : ℕ ↦ discreteMatrixKernel transitionMatrix ^ n)
        (P := P) (X := X) hs7_rec)
  have hνuniv_lt_top : (ν Set.univ) < ⊤ := by
    rw [returnCycleOccupationMeasure_univ_eq_expectedFirstReturnTime
      (κ := fun n : ℕ ↦ discreteMatrixKernel transitionMatrix ^ n) (P := P) (X := X) s7]
    exact hs7_posrec
  have hνs6_lt_top : (ν ({s6} : Set State)) < ⊤ := by
    exact lt_of_le_of_lt (measure_mono (by simp)) hνuniv_lt_top
  have hνs8_lt_top : (ν ({s8} : Set State)) < ⊤ := by
    exact lt_of_le_of_lt (measure_mono (by simp)) hνuniv_lt_top
  have hνself :
      ν ({s7} : Set State) = 1 :=
    returnCycleOccupationMeasure_apply_singleton_self
      (κ := fun n : ℕ ↦ discreteMatrixKernel transitionMatrix ^ n) (P := P) (X := X) s7
  have hνs1 :
      ν ({s1} : Set State) = 0 :=
    figure17_1_returnCycleOccupationMeasure_closedClass_outside_eq_zero
      (P := P) (X := X) (hx := Or.inr <| Or.inl rfl) (hy := Or.inl rfl)
  have hνs2 :
      ν ({s2} : Set State) = 0 :=
    figure17_1_returnCycleOccupationMeasure_closedClass_outside_eq_zero
      (P := P) (X := X) (hx := Or.inr <| Or.inl rfl) (hy := Or.inr <| Or.inl rfl)
  have hνs3 :
      ν ({s3} : Set State) = 0 :=
    figure17_1_returnCycleOccupationMeasure_closedClass_outside_eq_zero
      (P := P) (X := X) (hx := Or.inr <| Or.inl rfl) (hy := Or.inr <| Or.inr <| Or.inl rfl)
  have hνs4 :
      ν ({s4} : Set State) = 0 :=
    figure17_1_returnCycleOccupationMeasure_closedClass_outside_eq_zero
      (P := P) (X := X) (hx := Or.inr <| Or.inl rfl) (hy := Or.inr <| Or.inr <| Or.inr <| Or.inl rfl)
  have hνs5 :
      ν ({s5} : Set State) = 0 :=
    figure17_1_returnCycleOccupationMeasure_closedClass_outside_eq_zero
      (P := P) (X := X) (hx := Or.inr <| Or.inl rfl) (hy := Or.inr <| Or.inr <| Or.inr <| Or.inr rfl)
  have hs6balance := (discreteMatrixKernel_invariant_iff transitionMatrix
    ν).mp hνinv s6
  have hs8balance := (discreteMatrixKernel_invariant_iff transitionMatrix
    ν).mp hνinv s8
  have hs6eq :
      ((ν ({s8} : Set State)) * (1 / 2 : ℝ≥0∞)) =
        ν ({s6} : Set State) := by
    have hsupport :
        ∀ y ∉ ({s8} : Finset State),
          (ν ({y} : Set State)) *
            transitionMatrix y s6 = 0 := by
      intro y hy
      fin_cases y <;> simp [transitionMatrix, hνs1, hνs2, hνs3, hνs4, hνs5] at hy ⊢
    rw [tsum_eq_sum hsupport] at hs6balance
    simpa [transitionMatrix] using hs6balance
  have hs8eq :
      ((ν ({s6} : Set State)) * (3 / 4 : ℝ≥0∞)) +
          ((ν ({s7} : Set State)) * (1 : ℝ≥0∞)) =
        ν ({s8} : Set State) := by
    have hsupport :
        ∀ y ∉ ({s6, s7} : Finset State),
          (ν ({y} : Set State)) *
            transitionMatrix y s8 = 0 := by
      intro y hy
      fin_cases y <;> simp [transitionMatrix, hνs1, hνs2, hνs3, hνs4, hνs5] at hy ⊢
    rw [tsum_eq_sum hsupport] at hs8balance
    simpa [Finset.sum_insert, transitionMatrix] using hs8balance
  have hs6real := congrArg ENNReal.toReal hs6eq
  have hs8real := congrArg ENNReal.toReal hs8eq
  have hνself_real :
      (ν ({s7} : Set State)).toReal = 1 := by
    simp [hνself]
  have hs8half_ne_top :
      (ν ({s8} : Set State)) *
        (1 / 2 : ℝ≥0∞) ≠ ∞ := by
    exact ENNReal.mul_ne_top hνs8_lt_top.ne (ENNReal.div_ne_top (by norm_num) (by norm_num))
  have hs6threeQuarter_ne_top :
      (ν ({s6} : Set State)) *
        (3 / 4 : ℝ≥0∞) ≠ ∞ := by
    exact ENNReal.mul_ne_top hνs6_lt_top.ne (ENNReal.div_ne_top (by norm_num) (by norm_num))
  have hs7one_ne_top :
      (ν ({s7} : Set State)) *
        (1 : ℝ≥0∞) ≠ ∞ := by
    rw [hνself]
    simp
  rw [ENNReal.toReal_mul] at hs6real
  rw [ENNReal.toReal_add hs6threeQuarter_ne_top hs7one_ne_top, ENNReal.toReal_mul,
    ENNReal.toReal_mul, hνself_real] at hs8real
  norm_num at hs6real hs8real
  have hs6mass_real :
      (ν ({s6} : Set State)).toReal = 4 / 5 := by
    linarith
  have hs8mass_real :
      (ν ({s8} : Set State)).toReal = 8 / 5 := by
    linarith
  have hs6mass :
      ν ({s6} : Set State) = (4 : ℝ≥0∞) / 5 := by
    exact (ENNReal.toReal_eq_toReal_iff' hνs6_lt_top.ne (ENNReal.div_ne_top (by norm_num) (by norm_num))).1
      (by simpa [ENNReal.toReal_div] using hs6mass_real)
  have hs8mass :
      ν ({s8} : Set State) = (8 : ℝ≥0∞) / 5 := by
    exact (ENNReal.toReal_eq_toReal_iff' hνs8_lt_top.ne (ENNReal.div_ne_top (by norm_num) (by norm_num))).1
      (by simpa [ENNReal.toReal_div] using hs8mass_real)
  have huniv :
      ν Set.univ = (17 : ℝ≥0∞) / 5 := by
    have hunivSet :
        (Set.univ : Set State) = ({s1, s2, s3, s4, s5, s6, s7, s8} : Set State) := by
      ext x
      fin_cases x <;> simp
    have hunivFinsetSet :
        ({s1, s2, s3, s4, s5, s6, s7, s8} : Set State) =
          (({s1, s2, s3, s4, s5, s6, s7, s8} : Finset State) : Set State) := by
      ext x
      fin_cases x <;> simp
    calc
      ν Set.univ =
          ν
            (({s1, s2, s3, s4, s5, s6, s7, s8} : Finset State) : Set State) := by
              rw [hunivSet, hunivFinsetSet]
      _ =
          Finset.sum ({s1, s2, s3, s4, s5, s6, s7, s8} : Finset State) fun x ↦
            ν ({x} : Set State) := by
              simpa using
                (sum_measure_singleton
                  (μ := ν)
                  (s := ({s1, s2, s3, s4, s5, s6, s7, s8} : Finset State))).symm
      _ = (17 : ℝ≥0∞) / 5 := by
            have hclosed :
                ν ({s6, s7, s8} : Set State) =
                  ν ({s6} : Set State) +
                    ν ({s7} : Set State) +
                    ν ({s8} : Set State) := by
              simpa [add_assoc] using
                (sum_measure_singleton
                  (μ := ν)
                  (s := ({s6, s7, s8} : Finset State))).symm
            have hsum :
                (Finset.sum ({s1, s2, s3, s4, s5, s6, s7, s8} : Finset State)
                  (fun x ↦ ν ({x} : Set State))) =
                    ν ({s6, s7, s8} : Set State) := by
              simpa [hνs1, hνs2, hνs3, hνs4, hνs5, add_assoc, add_left_comm, add_comm] using
                hclosed.symm
            rw [hsum, hclosed, hs6mass, hνself, hs8mass]
            have hfourFifths_ne_top : ((4 : ENNReal) / 5) ≠ ⊤ := by
              exact ENNReal.div_ne_top (by simp) (by norm_num)
            have heightFifths_ne_top : ((8 : ENNReal) / 5) ≠ ⊤ := by
              exact ENNReal.div_ne_top (by simp) (by norm_num)
            have hleft_mid_ne_top : ((4 : ENNReal) / 5 + 1) ≠ ⊤ := by
              simp [hfourFifths_ne_top]
            have hleft_ne_top : ((4 : ENNReal) / 5 + 1 + (8 : ENNReal) / 5) ≠ ⊤ := by
              simp [hleft_mid_ne_top, heightFifths_ne_top]
            have hright_ne_top : ((17 : ENNReal) / 5) ≠ ⊤ := by
              exact ENNReal.div_ne_top (by simp) (by norm_num)
            refine (ENNReal.toReal_eq_toReal_iff' hleft_ne_top hright_ne_top).mp ?_
            rw [ENNReal.toReal_add hleft_mid_ne_top heightFifths_ne_top,
              ENNReal.toReal_add hfourFifths_ne_top (by simp),
              ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_div]
            norm_num
  calc
    expectedFirstReturnTime P X s7 = ν Set.univ := by
      symm
      exact returnCycleOccupationMeasure_univ_eq_expectedFirstReturnTime
        (κ := fun n : ℕ ↦ discreteMatrixKernel transitionMatrix ^ n) (P := P) (X := X) s7
    _ = (17 : ENNReal) / 5 := huniv

/-- The expected first return time at state `8` is `17 / 8`. -/
private theorem figure17_1_expectedFirstReturnTime_s8 :
    expectedFirstReturnTime P X s8 = (17 : ENNReal) / 8 := by
  let ν : Measure State := returnCycleOccupationMeasure P X s8
  rcases figure17_1_closedClassStates_positiveRecurrent_owner (P := P) (X := X) with
    ⟨_, _, hs8_posrec⟩
  have hs8_rec : IsRecurrentState P X s8 :=
    positiveRecurrentState_isRecurrentState
      (κ := fun n : ℕ ↦ discreteMatrixKernel transitionMatrix ^ n) s8 hs8_posrec
  have hνinv :
      Kernel.Invariant (discreteMatrixKernel transitionMatrix)
        ν := by
    simpa [pow_one] using
      (recurrentState_returnCycleOccupationMeasure_comp_eq
        (κ := fun n : ℕ ↦ discreteMatrixKernel transitionMatrix ^ n)
        (P := P) (X := X) hs8_rec)
  have hνuniv_lt_top : (ν Set.univ) < ⊤ := by
    rw [returnCycleOccupationMeasure_univ_eq_expectedFirstReturnTime
      (κ := fun n : ℕ ↦ discreteMatrixKernel transitionMatrix ^ n) (P := P) (X := X) s8]
    exact hs8_posrec
  have hνself :
      ν ({s8} : Set State) = 1 :=
    returnCycleOccupationMeasure_apply_singleton_self
      (κ := fun n : ℕ ↦ discreteMatrixKernel transitionMatrix ^ n) (P := P) (X := X) s8
  have hνs1 :
      ν ({s1} : Set State) = 0 :=
    figure17_1_returnCycleOccupationMeasure_closedClass_outside_eq_zero
      (P := P) (X := X) (hx := Or.inr <| Or.inr rfl) (hy := Or.inl rfl)
  have hνs2 :
      ν ({s2} : Set State) = 0 :=
    figure17_1_returnCycleOccupationMeasure_closedClass_outside_eq_zero
      (P := P) (X := X) (hx := Or.inr <| Or.inr rfl) (hy := Or.inr <| Or.inl rfl)
  have hνs3 :
      ν ({s3} : Set State) = 0 :=
    figure17_1_returnCycleOccupationMeasure_closedClass_outside_eq_zero
      (P := P) (X := X) (hx := Or.inr <| Or.inr rfl) (hy := Or.inr <| Or.inr <| Or.inl rfl)
  have hνs4 :
      ν ({s4} : Set State) = 0 :=
    figure17_1_returnCycleOccupationMeasure_closedClass_outside_eq_zero
      (P := P) (X := X) (hx := Or.inr <| Or.inr rfl) (hy := Or.inr <| Or.inr <| Or.inr <| Or.inl rfl)
  have hνs5 :
      ν ({s5} : Set State) = 0 :=
    figure17_1_returnCycleOccupationMeasure_closedClass_outside_eq_zero
      (P := P) (X := X) (hx := Or.inr <| Or.inr rfl) (hy := Or.inr <| Or.inr <| Or.inr <| Or.inr rfl)
  have hs6balance := (discreteMatrixKernel_invariant_iff transitionMatrix
    ν).mp hνinv s6
  have hs7balance := (discreteMatrixKernel_invariant_iff transitionMatrix
    ν).mp hνinv s7
  have hs6mass :
      ν ({s6} : Set State) = 1 / 2 := by
    have hsupport :
        ∀ y ∉ ({s8} : Finset State),
          (ν ({y} : Set State)) *
            transitionMatrix y s6 = 0 := by
      intro y hy
      fin_cases y <;> simp [transitionMatrix, hνs1, hνs2, hνs3, hνs4, hνs5] at hy ⊢
    rw [tsum_eq_sum hsupport] at hs6balance
    simpa [hνself, transitionMatrix] using hs6balance.symm
  have hs7eq :
      ((ν ({s6} : Set State)) * (1 / 4 : ℝ≥0∞)) +
          ((ν ({s8} : Set State)) * (1 / 2 : ℝ≥0∞)) =
        ν ({s7} : Set State) := by
    have hsupport :
        ∀ y ∉ ({s6, s8} : Finset State),
          (ν ({y} : Set State)) *
            transitionMatrix y s7 = 0 := by
      intro y hy
      fin_cases y <;> simp [transitionMatrix, hνs1, hνs2, hνs3, hνs4, hνs5] at hy ⊢
    rw [tsum_eq_sum hsupport] at hs7balance
    simpa [hνself, Finset.sum_insert, transitionMatrix] using hs7balance
  have hs7mass : ν ({s7} : Set State) = (5 : ℝ≥0∞) / 8 := by
    have hs7real := congrArg ENNReal.toReal hs7eq
    have hs6quarter_ne_top :
        (ν ({s6} : Set State)) *
          (1 / 4 : ℝ≥0∞) ≠ ∞ := by
      rw [hs6mass]
      exact ENNReal.mul_ne_top (by simp) (ENNReal.div_ne_top (by norm_num) (by norm_num))
    have hs8half_ne_top :
        (ν ({s8} : Set State)) *
          (1 / 2 : ℝ≥0∞) ≠ ∞ := by
      rw [hνself]
      exact ENNReal.mul_ne_top (by simp) (ENNReal.div_ne_top (by norm_num) (by norm_num))
    have hs6mass_real :
        (ν ({s6} : Set State)).toReal = 1 / 2 := by
      simpa [ENNReal.toReal_div] using congrArg ENNReal.toReal hs6mass
    have hνself_real :
        (ν ({s8} : Set State)).toReal = 1 := by
      simp [hνself]
    rw [ENNReal.toReal_add hs6quarter_ne_top hs8half_ne_top, ENNReal.toReal_mul,
      ENNReal.toReal_mul, hs6mass_real, hνself_real] at hs7real
    have hs7mass_real :
        (ν ({s7} : Set State)).toReal = 5 / 8 := by
      norm_num at hs7real
      exact hs7real.symm
    exact
      (ENNReal.toReal_eq_toReal_iff'
        (lt_of_le_of_lt (measure_mono (by simp)) hνuniv_lt_top).ne
        (ENNReal.div_ne_top (by norm_num) (by norm_num))).1 <|
        by simpa [ENNReal.toReal_div] using hs7mass_real
  have huniv :
      ν Set.univ = (17 : ℝ≥0∞) / 8 := by
    have hunivSet :
        (Set.univ : Set State) = ({s1, s2, s3, s4, s5, s6, s7, s8} : Set State) := by
      ext x
      fin_cases x <;> simp
    have hunivFinsetSet :
        ({s1, s2, s3, s4, s5, s6, s7, s8} : Set State) =
          (({s1, s2, s3, s4, s5, s6, s7, s8} : Finset State) : Set State) := by
      ext x
      fin_cases x <;> simp
    calc
      ν Set.univ =
          ν
            (({s1, s2, s3, s4, s5, s6, s7, s8} : Finset State) : Set State) := by
              rw [hunivSet, hunivFinsetSet]
      _ =
          Finset.sum ({s1, s2, s3, s4, s5, s6, s7, s8} : Finset State) fun x ↦
            ν ({x} : Set State) := by
              simpa using
                (sum_measure_singleton
                  (μ := ν)
                  (s := ({s1, s2, s3, s4, s5, s6, s7, s8} : Finset State))).symm
      _ = (17 : ℝ≥0∞) / 8 := by
            have hclosed :
                ν ({s6, s7, s8} : Set State) =
                  ν ({s6} : Set State) +
                    ν ({s7} : Set State) +
                    ν ({s8} : Set State) := by
              simpa [add_assoc] using
                (sum_measure_singleton
                  (μ := ν)
                  (s := ({s6, s7, s8} : Finset State))).symm
            have hsum :
                (Finset.sum ({s1, s2, s3, s4, s5, s6, s7, s8} : Finset State)
                  (fun x ↦ ν ({x} : Set State))) =
                    ν ({s6, s7, s8} : Set State) := by
              simpa [hνs1, hνs2, hνs3, hνs4, hνs5, add_assoc, add_left_comm, add_comm] using
                hclosed.symm
            rw [hsum]
            rw [hclosed, hs6mass, hs7mass, hνself]
            change (1 / 2 : ℝ≥0∞) + 5 / 8 + 1 = (17 : ℝ≥0∞) / 8
            have hhalf_lt_top : (1 / 2 : ℝ≥0∞) < ⊤ := by
              exact ENNReal.div_lt_top (by simp) (by simp)
            have hfive_lt_top : (5 / 8 : ℝ≥0∞) < ⊤ := by
              exact ENNReal.div_lt_top (by simp) (by simp)
            have hone_lt_top : (1 : ℝ≥0∞) < ⊤ := by
              exact lt_top_iff_ne_top.2 (by simp)
            have hleft_lt_top : (1 / 2 : ℝ≥0∞) + 5 / 8 + 1 < ⊤ := by
              exact ENNReal.add_lt_top.2
                ⟨ENNReal.add_lt_top.2 ⟨hhalf_lt_top, hfive_lt_top⟩, hone_lt_top⟩
            have hleft_ne_top :
                (1 / 2 : ℝ≥0∞) + 5 / 8 + 1 ≠ ⊤ := by
              exact ne_of_lt hleft_lt_top
            have hright_lt_top : ((17 : ℝ≥0∞) / 8) < ⊤ := by
              exact lt_top_iff_ne_top.2 <| by
                simpa using
                  (ENNReal.div_ne_top (x := (17 : ℝ≥0∞)) (y := (8 : ℝ≥0∞))
                    (by simp) (by simp))
            have hright_ne_top : ((17 : ℝ≥0∞) / 8) ≠ ⊤ := by
              exact ne_of_lt hright_lt_top
            refine (ENNReal.toReal_eq_toReal_iff' hleft_ne_top hright_ne_top).mp ?_
            have hhalf_ne_top : (1 / 2 : ℝ≥0∞) ≠ ⊤ := ne_of_lt hhalf_lt_top
            have hfive_ne_top : (5 / 8 : ℝ≥0∞) ≠ ⊤ := ne_of_lt hfive_lt_top
            have hpair_ne_top : (1 / 2 : ℝ≥0∞) + 5 / 8 ≠ ⊤ := by
              exact ne_of_lt (ENNReal.add_lt_top.2 ⟨hhalf_lt_top, hfive_lt_top⟩)
            calc
              (((1 / 2 : ℝ≥0∞) + 5 / 8 + 1).toReal) = ((1 / 2 : ℝ≥0∞) + 5 / 8).toReal + 1 := by
                rw [ENNReal.toReal_add hpair_ne_top (by simp)]
                norm_num
              _ = (1 / 2 : ℝ≥0∞).toReal + (5 / 8 : ℝ≥0∞).toReal + 1 := by
                rw [ENNReal.toReal_add hhalf_ne_top hfive_ne_top]
              _ = (((17 : ℝ≥0∞) / 8).toReal) := by
                rw [ENNReal.toReal_div]
                norm_num
  calc
    expectedFirstReturnTime P X s8 = ν Set.univ := by
      symm
      exact returnCycleOccupationMeasure_univ_eq_expectedFirstReturnTime
        (κ := fun n : ℕ ↦ discreteMatrixKernel transitionMatrix ^ n) (P := P) (X := X) s8
    _ = (17 : ENNReal) / 8 := huniv

/-- In any realization of the eight-state matrix powers, the expected first positive return times
at `s6`, `s7`, and `s8` are `17 / 4`, `17 / 5`, and `17 / 8`, respectively. -/
theorem expectedFirstReturnTimes :
    (expectedFirstReturnTime P X s6 = (17 : ENNReal) / 4) ∧
      (expectedFirstReturnTime P X s7 = (17 : ENNReal) / 5) ∧
      expectedFirstReturnTime P X s8 = (17 : ENNReal) / 8 := by
  exact ⟨figure17_1_expectedFirstReturnTime_s6 (P := P) (X := X),
    figure17_1_expectedFirstReturnTime_s7 (P := P) (X := X),
    figure17_1_expectedFirstReturnTime_s8 (P := P) (X := X)⟩

/-- In any realization of the eight-state matrix powers, states `s6`, `s7`, and `s8` are positive recurrent. -/
theorem positiveRecurrent_s6_s7_s8 :
    {x | x = s6 ∨ x = s7 ∨ x = s8} ⊆ {x | IsPositiveRecurrentState P X x} := by
  -- The quoted return-time identities are finite, so the three closed-class states are positive
  -- recurrent by definition.
  intro x hx
  rcases expectedFirstReturnTimes (P := P) (X := X) with ⟨hs6, hs7, hs8⟩
  rcases hx with rfl | rfl | rfl
  · change expectedFirstReturnTime P X s6 < ⊤
    rw [hs6]
    exact lt_of_le_of_ne le_top (ENNReal.div_ne_top (by simp) (by norm_num))
  · change expectedFirstReturnTime P X s7 < ⊤
    rw [hs7]
    exact lt_of_le_of_ne le_top (ENNReal.div_ne_top (by simp) (by norm_num))
  · change expectedFirstReturnTime P X s8 < ⊤
    rw [hs8]
    exact lt_of_le_of_ne le_top (ENNReal.div_ne_top (by simp) (by norm_num))

end Realization

end ProbabilityTheory.EightStateExample

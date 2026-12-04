/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
-/

module

public import ReasLib.Probability.Kernel.InvariantDistributions
public import ReasLib.Probability.Kernel.MatrixAction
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

end ProbabilityTheory.EightStateExample

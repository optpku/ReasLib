/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/
module

public import ReasLib.FunctionalAnalysis.SequenceSpace.C0.Pairing
public import ReasLib.FunctionalAnalysis.SequenceSpace.RationalTimeOperator
public import ReasLib.FunctionalAnalysis.SequenceSpace.RationalTimeOperator.Quadratic
public import ReasLib.MeasureTheory.UnitL2.IntervalCoordinateOperator
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Rational-time Gram identities

This module derives the Gram expansion for the interval-coordinate operator.
-/

namespace L1Seq

open scoped InnerProductSpace

/-- The inner product of two weighted interval-coordinate summands is their
rational-time Gram coefficient. -/
private theorem intervalCoordinateSummand_inner (a : L1Seq) (n m : ℕ) :
    ⟪a n • UnitL2.rationalIntervalVec n, a m • UnitL2.rationalIntervalVec m⟫_ℝ =
      min (rationalTime n) (rationalTime m) * a n * a m := by
  -- Pull the two real scalars outside, then use the interval-indicator Gram formula.
  rw [real_inner_smul_left, real_inner_smul_right]
  unfold UnitL2.rationalIntervalVec
  rw [UnitL2.inner_intervalVec_of_mem_Ioo _ _
    (rationalTime_mem_Ioo n) (rationalTime_mem_Ioo m)]
  ring

/-- The self-inner-product of the interval-coordinate synthesis is the iterated sum
of pairwise inner products of its summands. -/
private theorem inner_intervalCoordinateSeries_eq_tsum (a : L1Seq) :
    ⟪∑' n : ℕ, a n • UnitL2.rationalIntervalVec n,
        ∑' n : ℕ, a n • UnitL2.rationalIntervalVec n⟫_ℝ =
      ∑' n : ℕ, ∑' m : ℕ,
        ⟪a n • UnitL2.rationalIntervalVec n,
          a m • UnitL2.rationalIntervalVec m⟫_ℝ := by
  -- Norm summability supplies the summability needed in both arguments.
  have hSummable : Summable (fun n : ℕ ↦ a n • UnitL2.rationalIntervalVec n) :=
    (summable_norm_smul_rationalIntervalVec a).of_norm
  -- Continuity of the inner product expands its first argument.
  calc
    ⟪∑' n : ℕ, a n • UnitL2.rationalIntervalVec n,
        ∑' n : ℕ, a n • UnitL2.rationalIntervalVec n⟫_ℝ =
        ∑' n : ℕ, ⟪a n • UnitL2.rationalIntervalVec n,
          ∑' m : ℕ, a m • UnitL2.rationalIntervalVec m⟫_ℝ := by
      simpa only [innerSLFlip_apply_apply] using
        (innerSLFlip ℝ (∑' m : ℕ, a m • UnitL2.rationalIntervalVec m)).map_tsum hSummable
    _ = ∑' n : ℕ, ∑' m : ℕ,
        ⟪a n • UnitL2.rationalIntervalVec n,
          a m • UnitL2.rationalIntervalVec m⟫_ℝ := by
      -- Expand the second argument separately for each outer summand.
      apply tsum_congr
      intro n
      simpa only [innerSL_apply_apply] using
        (innerSL ℝ (a n • UnitL2.rationalIntervalVec n)).map_tsum hSummable

/-- The rational-time Gram series equals the self-inner-product of the
interval-coordinate synthesis. -/
private theorem gramTsum_eq_inner_intervalCoordinateSeries (a : L1Seq) :
    (∑' p : ℕ × ℕ,
      min (rationalTime p.1) (rationalTime p.2) * a p.1 * a p.2) =
      ⟪∑' n : ℕ, a n • UnitL2.rationalIntervalVec n,
        ∑' n : ℕ, a n • UnitL2.rationalIntervalVec n⟫_ℝ := by
  -- Absolute summability permits conversion from the product sum to an iterated sum.
  have hKernelNorm : Summable (fun p : ℕ × ℕ ↦
      ‖min (rationalTime p.1) (rationalTime p.2) * a p.1 * a p.2‖) := by
    simpa only [Real.norm_eq_abs] using L1Seq.summable_abs_rationalTimeKernel a
  have hKernel : Summable (fun p : ℕ × ℕ ↦
      min (rationalTime p.1) (rationalTime p.2) * a p.1 * a p.2) :=
    hKernelNorm.of_norm
  rw [hKernel.tsum_prod]
  -- Replace every scalar kernel coefficient by its interval-vector inner product.
  simp_rw [← intervalCoordinateSummand_inner]
  exact (inner_intervalCoordinateSeries_eq_tsum a).symm

/-- The full rational-time Gram series of an `L1Seq` is the squared `UnitL2` norm of
its image under `intervalCoordinateOperator`. -/
public theorem rationalTimeGram_eq_norm_sq (a : L1Seq) :
    (∑' p : ℕ × ℕ,
      min (rationalTime p.1) (rationalTime p.2) * a p.1 * a p.2) =
      ‖intervalCoordinateOperator a‖ ^ 2 := by
  -- Identify the Gram sum with the synthesis self-inner-product.
  rw [gramTsum_eq_inner_intervalCoordinateSeries]
  -- Fold the synthesis back into the operator and use the Hilbert-space norm identity.
  rw [← intervalCoordinateOperator_apply, real_inner_self_eq_norm_sq]

/-- Multiplying a weighted strict-upper tail by its row coordinate gives the
corresponding row of the quadratic kernel. -/
private theorem positiveOperatorTail_mul_eq_upperRow (a : L1Seq) (n : ℕ) :
    (∑' m : ℕ,
      if n < m then min (rationalTime n) (rationalTime m) * a m else 0) * a n =
      ∑' m : ℕ,
        if n < m then
          min (rationalTime n) (rationalTime m) * a n * a m else 0 := by
  -- Move the row coordinate into the series and normalize each kernel term.
  rw [← tsum_mul_right]
  apply tsum_congr
  intro m
  by_cases hnm : n < m
  · simp only [ite_eq_left hnm]
    ring
  · simp only [ite_eq_right hnm, zero_mul]

/-- The quadratic pairing for `positiveOperator` is its diagonal series plus
twice its strict-upper-triangle series. -/
private theorem positiveOperator_pairing_eq_diag_add_two_upper (a : L1Seq) :
    C0Seq.pairingL (positiveOperator a) a =
      (∑' n : ℕ, rationalTime n * (a n) ^ 2) +
        2 * (∑' n : ℕ, ∑' m : ℕ,
          if n < m then
            min (rationalTime n) (rationalTime m) * a n * a m else 0) := by
  -- Absolute summability justifies splitting the diagonal and tail contributions.
  have hDiagonal : Summable (fun n : ℕ ↦ rationalTime n * (a n) ^ 2) :=
    (summable_abs_rationalTimeDiagonal a).of_abs
  have hOffDiagonal : Summable (fun n : ℕ ↦
      (2 * ∑' m : ℕ,
        if n < m then min (rationalTime n) (rationalTime m) * a m else 0) * a n) :=
    (summable_abs_rationalTimeStrictUpperRows a).of_abs
  -- Expand the pairing coordinatewise and split the resulting summable series.
  calc
    C0Seq.pairingL (positiveOperator a) a =
        ∑' n : ℕ, (rationalTime n * (a n) ^ 2 +
          (2 * ∑' m : ℕ,
            if n < m then min (rationalTime n) (rationalTime m) * a m else 0) * a n) := by
      rw [C0Seq.pairingL_apply]
      apply tsum_congr
      intro n
      rw [positiveOperator_apply]
      ring
    _ = (∑' n : ℕ, rationalTime n * (a n) ^ 2) +
        ∑' n : ℕ,
          (2 * ∑' m : ℕ,
            if n < m then min (rationalTime n) (rationalTime m) * a m else 0) * a n :=
      hDiagonal.tsum_add hOffDiagonal
    _ = (∑' n : ℕ, rationalTime n * (a n) ^ 2) +
        ∑' n : ℕ, 2 * (∑' m : ℕ,
          if n < m then
            min (rationalTime n) (rationalTime m) * a n * a m else 0) := by
      congr 1
      apply tsum_congr
      intro n
      rw [← positiveOperatorTail_mul_eq_upperRow a n]
      ring
    _ = (∑' n : ℕ, rationalTime n * (a n) ^ 2) +
        2 * (∑' n : ℕ, ∑' m : ℕ,
          if n < m then
            min (rationalTime n) (rationalTime m) * a n * a m else 0) := by
      rw [tsum_mul_left]

/-- The quadratic pairing of `positiveOperator a` with `a` is the rational-time
Gram double series. -/
public theorem positiveOperator_quadratic_eq_gram (a : L1Seq) :
    C0Seq.pairingL (positiveOperator a) a =
      ∑' p : ℕ × ℕ,
        min (rationalTime p.1) (rationalTime p.2) * a p.1 * a p.2 := by
  -- Pass through the diagonal-plus-upper expansion of the quadratic form.
  calc
    C0Seq.pairingL (positiveOperator a) a =
        (∑' n : ℕ, rationalTime n * (a n) ^ 2) +
          2 * (∑' n : ℕ, ∑' m : ℕ,
            if n < m then
              min (rationalTime n) (rationalTime m) * a n * a m else 0) :=
      positiveOperator_pairing_eq_diag_add_two_upper a
    _ = ∑' p : ℕ × ℕ,
        min (rationalTime p.1) (rationalTime p.2) * a p.1 * a p.2 :=
      rationalTime_diag_add_two_upper_eq_tsum a

/-- The quadratic pairing of `positiveOperator a` with `a` is the squared norm of
the image of `a` under `intervalCoordinateOperator`. -/
public theorem positiveOperator_quadratic_eq_norm_sq (a : L1Seq) :
    C0Seq.pairingL (positiveOperator a) a =
      ‖intervalCoordinateOperator a‖ ^ 2 := by
  -- Chain the quadratic Gram identity with the interval-coordinate norm identity.
  calc
    C0Seq.pairingL (positiveOperator a) a =
        ∑' p : ℕ × ℕ,
          min (rationalTime p.1) (rationalTime p.2) * a p.1 * a p.2 :=
      positiveOperator_quadratic_eq_gram a
    _ = ‖intervalCoordinateOperator a‖ ^ 2 :=
      rationalTimeGram_eq_norm_sq a

end L1Seq

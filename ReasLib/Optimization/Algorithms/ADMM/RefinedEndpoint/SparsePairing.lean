/-
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Qiming Dai
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import ReasLib.Optimization.Algorithms.ADMM.RefinedEndpoint.GramBounds
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Sparse pairings of the period-1024 Fourier vectors

A sparse list of integer coefficients represents a real linear combination of
first-image and scaled multiplier vectors. Bilinearity expands the inner product
of two such combinations into a double weighted sum of Gram entries. The
integer pairing interval therefore encloses the actual inner product after
division by the common denominator.

The sparse vectors used in the certificate realize the scaled support normals,
the comparisons with the origin and other phases, and the scaled multiplier
displacement.
-/

@[expose] public section

namespace ConsensusADMM.RefinedEndpoint.Certificate

open Period1024
open scoped RealInnerProductSpace

/-- A flattened block index denotes an actual vector of the Fourier orbit. -/
noncomputable def orbitVertex (i : ℕ) : Ambient :=
  gramFamily (decide (1024 ≤ i)) (i : Phase)

/-- The first index block is the first image orbit. -/
theorem orbitVertex_eta (i : ℕ) (hi : i < 1024) :
    orbitVertex i = eta (i : Phase) := by
  simp [orbitVertex, gramFamily, Nat.not_le.mpr hi]

/-- The second index block is the scaled multiplier orbit. -/
theorem orbitVertex_multiplier (i : ℕ) :
    orbitVertex (1024 + i) = scaledMultiplier (i : Phase) := by
  have hi : 1024 ≤ 1024 + i := by omega
  simp only [orbitVertex, hi, decide_true, gramFamily, ite_true]
  apply congrArg scaledMultiplier
  change ((1024 + i : ℕ) : ZMod 1024) = (i : ZMod 1024)
  rw [Nat.cast_add, show ((1024 : ℕ) : ZMod 1024) = 0 from ZMod.natCast_self 1024,
    zero_add]

/-- The first flattened index evaluates to the eta vector at phase zero. -/
@[simp] theorem orbitVertex_zero : orbitVertex 0 = eta 0 := by
  simpa using orbitVertex_eta 0 (by decide)

/-- The last index of the eta block evaluates to the eta vector at phase `-1`. -/
@[simp] theorem orbitVertex_1023 : orbitVertex 1023 = eta (-1) := by
  rw [orbitVertex_eta 1023 (by decide)]
  apply congrArg eta
  change ((1023 : ℕ) : ZMod 1024) = -(1 : ZMod 1024)
  rw [← zero_sub (1 : ZMod 1024), eq_sub_iff_add_eq, ← Nat.cast_one, ← Nat.cast_add]
  exact ZMod.natCast_self 1024

/-- The first index of the multiplier block evaluates to the scaled multiplier at phase zero. -/
@[simp] theorem orbitVertex_1024 : orbitVertex 1024 = scaledMultiplier 0 := by
  simpa using orbitVertex_multiplier 0

/-- The last index of the multiplier block evaluates to the scaled multiplier at phase `-1`. -/
@[simp] theorem orbitVertex_2047 : orbitVertex 2047 = scaledMultiplier (-1) := by
  rw [show 2047 = 1024 + 1023 by decide, orbitVertex_multiplier]
  apply congrArg scaledMultiplier
  change ((1023 : ℕ) : ZMod 1024) = -(1 : ZMod 1024)
  rw [← zero_sub (1 : ZMod 1024), eq_sub_iff_add_eq, ← Nat.cast_one, ← Nat.cast_add]
  exact ZMod.natCast_self 1024

/-- The integer circulant index agrees with subtraction in the cyclic group. -/
theorem phase_difference_val (i j : ℕ) :
    ((j : Phase) - (i : Phase)).val =
      (j % 1024 + 1024 - i % 1024) % 1024 := by
  change ((j : ZMod 1024) - (i : ZMod 1024)).val = _
  have hi : i % 1024 ≤ j % 1024 + 1024 := by
    have := Nat.mod_lt i (by decide : 0 < 1024)
    omega
  have heq : ((j % 1024 + 1024 - i % 1024 : ℕ) : ZMod 1024) =
      (j : ZMod 1024) - (i : ZMod 1024) := by
    rw [Nat.cast_sub hi, Nat.cast_add]
    simp only [ZMod.natCast_mod, ZMod.natCast_self, add_zero]
  have hv := congrArg ZMod.val heq
  simpa only [ZMod.val_natCast, ADMM.RefinedEndpoint.Data.period] using hv.symm

/-- Each flattened Gram entry encloses the corresponding actual inner product. -/
theorem gramEntryNumerator_contains (i j : ℕ) :
    ((gramEntryNumerator i j).toRat gramDenominator).Contains
      (inner ℝ (orbitVertex i) (orbitVertex j)) := by
  simpa only [orbitVertex, gramEntryNumerator, phase_difference_val] using
    gramNumerator_contains (decide (1024 ≤ i)) (decide (1024 ≤ j))
      (i : Phase) (j : Phase)

/-- Interpret a sparse integer list as a real linear combination of orbit vectors. -/
noncomputable def sparseValue (A : SparseVector) : Ambient :=
  (A.map fun a ↦ (a.2 : ℝ) • orbitVertex a.1).sum

/-- The empty sparse list evaluates to the zero vector. -/
theorem sparseValue_nil : sparseValue [] = 0 := rfl

/-- The realization of a cons is the head coefficient times its orbit vector plus the realization of the tail. -/
theorem sparseValue_cons (a : ℕ × ℤ) (A : SparseVector) :
    sparseValue (a :: A) = (a.2 : ℝ) • orbitVertex a.1 + sparseValue A := rfl

/-- The first sparse normal realizes the phase-zero first support normal scaled by the positive upper-factor denominator. -/
theorem firstNormal_sparseValue :
    sparseValue firstNormalNumerator = (upperDenominator : ℝ) •
      firstSupportNormal ADMM.RefinedEndpoint.upper eta scaledMultiplier 0 := by
  simp only [firstNormalNumerator, sparseValue, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, orbitVertex_1023, orbitVertex_zero,
    orbitVertex_1024, orbitVertex_2047, Int.cast_neg, Int.cast_sub, neg_smul,
    sub_smul, firstSupportNormal, imageVertex, displacement, zero_sub,
    smul_sub, smul_add, smul_smul, upper_scaled]
  abel

/-- The second sparse normal realizes the phase-zero second support normal scaled by the same positive upper-factor denominator. -/
theorem secondNormal_sparseValue :
    sparseValue secondNormalNumerator = (upperDenominator : ℝ) •
      secondSupportNormal ADMM.RefinedEndpoint.upper scaledMultiplier 0 := by
  simp only [secondNormalNumerator, sparseValue, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, orbitVertex_1024, orbitVertex_2047,
    Int.cast_sub, sub_smul, secondSupportNormal, displacement, zero_sub,
    smul_sub, smul_add, smul_smul, upper_scaled]
  abel

/-- Code zero is the first-block support comparison with the origin. -/
theorem firstTarget_zero : sparseValue (firstTarget 0) =
    imageVertex eta scaledMultiplier 0 := by
  rw [firstTarget, ite_eq_left (rfl : (0 : ℕ) = 0)]
  simp only [sparseValue, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, orbitVertex_zero, orbitVertex_1024,
    orbitVertex_2047, Int.cast_one, Int.cast_neg, one_smul, neg_one_smul,
    imageVertex, displacement, zero_sub]
  abel

/-- Codes strictly between zero and 1024 give the first-block vertex differences from phase zero to the coded phase. -/
theorem firstTarget_pos (j : ℕ) (hj : 0 < j) (hN : j < 1024) :
    sparseValue (firstTarget j) =
      imageVertex eta scaledMultiplier 0 - imageVertex eta scaledMultiplier (j : Phase) := by
  simp only [firstTarget, Nat.ne_of_gt hj, ite_false, sparseValue, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, add_zero, orbitVertex_zero,
    orbitVertex_1024, orbitVertex_2047, orbitVertex_eta j hN, orbitVertex_multiplier,
    Nat.cast_sub (Nat.succ_le_iff.mpr hj), Nat.cast_one, Int.cast_one, Int.cast_neg,
    one_smul, neg_one_smul, imageVertex, displacement, zero_sub]
  abel

/-- Code zero is the second-block support comparison with the origin. -/
theorem secondTarget_zero : sparseValue (secondTarget 0) = eta 0 := by
  simp [secondTarget, sparseValue]

/-- Codes strictly between zero and 1024 give the eta vertex differences from phase zero to the coded phase. -/
theorem secondTarget_pos (j : ℕ) (hj : 0 < j) (hN : j < 1024) :
    sparseValue (secondTarget j) = eta 0 - eta (j : Phase) := by
  simp [secondTarget, Nat.ne_of_gt hj, sparseValue, orbitVertex_eta j hN,
    sub_eq_add_neg]

/-- The sparse residual realizes the scaled multiplier displacement from phase `-1` to phase zero. -/
theorem residual_sparseValue : sparseValue residualVector = displacement scaledMultiplier 0 := by
  simp [residualVector, sparseValue, displacement, sub_eq_add_neg]

/-- The real inner product with a sparse realization in the right slot is the sum of the coefficient-weighted inner products with its orbit vectors. -/
theorem inner_sparseValue_right (x : Ambient) (B : SparseVector) :
    inner ℝ x (sparseValue B) =
      (B.map fun b ↦ (b.2 : ℝ) * inner ℝ x (orbitVertex b.1)).sum := by
  induction B with
  | nil => simp [sparseValue]
  | cons b B ih =>
    simp only [sparseValue_cons, inner_add_right, real_inner_smul_right,
      List.map_cons, List.sum_cons, ih]

/-- The real inner product of two sparse realizations is the double list sum of the orbit inner products weighted by the products of their integer coefficients. -/
theorem sparseValue_inner (A B : SparseVector) :
    inner ℝ (sparseValue A) (sparseValue B) =
      (A.map fun a ↦ (B.map fun b ↦
        ((a.2 * b.2 : ℤ) : ℝ) * inner ℝ (orbitVertex a.1) (orbitVertex b.1)).sum).sum := by
  induction A with
  | nil => simp [sparseValue]
  | cons a A ih =>
    simp only [sparseValue_cons, inner_add_left, real_inner_smul_left,
      List.map_cons, List.sum_cons, ih, inner_sparseValue_right]
    congr 1
    rw [← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro b _
    push_cast
    ring

/-- The sparse integer pairing is sound for the actual Fourier orbit. -/
theorem pairNumerator_contains (A B : SparseVector) :
    ((pairNumerator A B).toRat gramDenominator).Contains
      (inner ℝ (sparseValue A) (sparseValue B)) := by
  rw [sparseValue_inner]
  exact IntInterval.contains_sum_map A _ _ _ (fun a _ ↦
    IntInterval.contains_sum_map B _ _ _ (fun b _ ↦
      IntInterval.contains_scale (gramEntryNumerator_contains a.1 b.1) (a.2 * b.2)))

end ConsensusADMM.RefinedEndpoint.Certificate

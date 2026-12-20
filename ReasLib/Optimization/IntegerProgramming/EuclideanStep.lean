/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.Int.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Matrix form of an integer Euclidean step

Right multiplication by a unimodular integer matrix sends the row `(a, b)` to
`(b, a - ⌊a / b⌋ * b)` for nonzero `b`, using floor division. Each step matrix
has determinant `-1` and an explicit integer inverse. A finite Euclidean-step
sequence records the successive pairs up to a zero second entry and determines an
ordered product of the step matrices.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 1.5.1.
-/

@[expose] public section

open scoped Matrix

namespace Int

/-- The Euclidean-step remainder attached to integers `a` and `b`, given by
`a - Int.fdiv a b * b`. -/
def euclideanStepRemainder (a b : ℤ) : ℤ :=
  a - Int.fdiv a b * b

/-- The Euclidean-step matrix attached to integers `a` and `b` is the `2 × 2`
integer matrix `!![0, 1; 1, -Int.fdiv a b]`. -/
def euclideanStepMatrix (a b : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![0, 1; 1, -Int.fdiv a b]

/-- The Euclidean-step remainder agrees with the canonical floor remainder `Int.fmod`. -/
theorem euclideanStepRemainder_eq_fmod (a b : ℤ) :
    euclideanStepRemainder a b = Int.fmod a b := by
  rw [euclideanStepRemainder, Int.fmod_def]
  ring

/-- Right multiplication by `euclideanStepMatrix a b` sends the row `![a, b]` to
`![b, euclideanStepRemainder a b]`. -/
theorem vecMul_euclideanStepMatrix (a b : ℤ) (_hb : b ≠ 0) :
    (![a, b] : Fin 2 → ℤ) ᵥ* euclideanStepMatrix a b = ![b, euclideanStepRemainder a b] := by
  ext i
  fin_cases i
  · simp [Matrix.vecMul, dotProduct, euclideanStepMatrix, Fin.sum_univ_two]
  · simp [Matrix.vecMul, dotProduct, euclideanStepMatrix, euclideanStepRemainder,
      Fin.sum_univ_two]
    ring

/-- The determinant of `euclideanStepMatrix a b` is a unit in `ℤ`. -/
theorem isUnit_det_euclideanStepMatrix (a b : ℤ) :
    IsUnit (euclideanStepMatrix a b).det := by
  simp [euclideanStepMatrix, Matrix.det_fin_two_of]

/-- For nonzero `b`, the inverse of the Euclidean-step matrix is the explicit
integer matrix with entries `Int.fdiv a b`, `1`, `1`, and `0`. -/
theorem euclideanStepMatrix_inv
    (a b : ℤ)
    (hb : b ≠ 0) :
    (euclideanStepMatrix a b)⁻¹ = (!![Int.fdiv a b, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) := by
  by_cases hzero : b = 0
  · exact (hb hzero).elim
  · apply Matrix.inv_eq_left_inv
    ext i j
    fin_cases i
    · fin_cases j
      · simp [euclideanStepMatrix, Matrix.mul_apply, Fin.sum_univ_two]
      · simp [euclideanStepMatrix, Matrix.mul_apply, Fin.sum_univ_two]
    · fin_cases j
      · simp [euclideanStepMatrix, Matrix.mul_apply, Fin.sum_univ_two]
      · simp [euclideanStepMatrix, Matrix.mul_apply, Fin.sum_univ_two]

/-- A finite Euclidean-step sequence from `(a, b)` starts at `(a, b)`, has nonzero second
component at each preterminal state, follows the Euclidean update
`(x, y) ↦ (y, euclideanStepRemainder x y)` at every step, and ends with second component `0`. -/
def IsEuclideanStepSequence
    (a b : ℤ)
    (n : ℕ)
    (ab : Fin (n + 1) → ℤ × ℤ) : Prop :=
  ab 0 = (a, b) ∧
    (∀ i : Fin n, (ab i.castSucc).2 ≠ 0) ∧
    (∀ i : Fin n,
      ab i.succ =
        ((ab i.castSucc).2,
          Int.euclideanStepRemainder (ab i.castSucc).1 (ab i.castSucc).2)) ∧
    (ab (Fin.last n)).2 = 0

/-- The ordered product of the Euclidean-step matrices attached to the preterminal states of
`ab`. -/
def euclideanStepProduct
    (n : ℕ)
    (ab : Fin (n + 1) → ℤ × ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  (List.ofFn fun i : Fin n =>
    Int.euclideanStepMatrix (ab i.castSucc).1 (ab i.castSucc).2).prod

/-- Expanding `euclideanStepProduct` gives the ordered `List.ofFn` product of the step matrices
along `ab`. -/
theorem euclideanStepProduct_def
    (n : ℕ)
    (ab : Fin (n + 1) → ℤ × ℤ) :
    Int.euclideanStepProduct n ab =
      (List.ofFn fun i : Fin n =>
        Int.euclideanStepMatrix (ab i.castSucc).1 (ab i.castSucc).2).prod := by
  rfl

/-- Each Euclidean-step matrix has determinant `-1`. -/
theorem euclideanStepMatrix_det_eq_neg_one
    (a b : ℤ) :
    (Int.euclideanStepMatrix a b).det = -1 := by
  rw [Int.euclideanStepMatrix, Matrix.det_fin_two_of]
  simp

end Int

end

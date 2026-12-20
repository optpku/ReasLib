/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, ReasLib, ReasBook
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/
module

public import ReasLib.Optimization.DFP.Polar.Normalized.AngularScale
public import ReasLib.Optimization.DFP.Polar.EqualAngleCycle

/-!
# The equal-angle polar DFP recurrence

The prescribed initial Hessian, angular scale, and gradient feedback determine the
raw two-phase orbit. Diagonal normalization gives its exact two-step map.
-/

public section
noncomputable section

open scoped Matrix

namespace DFP.Polar.EqualAngleRecurrence

open Normalized.AngularScale

/-- The common angle in cycle `j`, given by the index to the power `-2/3`. -/
def tau (j0 j : ℕ) : ℝ := (((j0 + j : ℕ) : ℝ)) ^ (-(2 / 3 : ℝ))

/-- The reciprocal of the cycle index `j0 + j`. -/
def inverseIndex (j0 j : ℕ) : ℝ := (((j0 + j : ℕ) : ℝ))⁻¹

/-- The prescribed initial polar Hessian matrix. -/
def initialMatrix (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  rawMatrix t (9 / 4, 3 / 2, 2)

/-- The prescribed initial inverse Hessian. -/
def initialInverseHessian (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(8 / 9) * t ^ 2, -(2 / 3) * t; -(2 / 3) * t, 1]

/-- Feedback is evaluated on the even raw
matrix at the beginning of the cycle and is shared by both stages. -/
def multiplier (j0 j : ℕ) (Z : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  feedback EqualAngleCycle.gain (inverseIndex j0 j) (tau j0 j ^ 2 * Z 0 0)

/-- The two actual raw polar updates with equal
angles and the same intermediate gradient factor. -/
def cycleMatrix (j0 j : ℕ) (Z : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  DFP.Polar.matrixStep
    (DFP.Polar.matrixStep Z (tau j0 j) 1 (multiplier j0 j Z))
    (tau j0 j) (multiplier j0 j Z) 1

/-- The fixed even matrices are defined by the
raw two-stage recurrence, without a feasibility or trajectory assumption. -/
def evenMatrix (j0 : ℕ) : ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => initialMatrix (tau j0 0)
  | j + 1 => cycleMatrix j0 j (evenMatrix j0 j)

/-- The intermediate matrix is the first raw stage. -/
def oddMatrix (j0 j : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  DFP.Polar.matrixStep (evenMatrix j0 j) (tau j0 j)
    1 (multiplier j0 j (evenMatrix j0 j))

/-- Interleaving the two phases gives all raw matrices. -/
def matrix (j0 : ℕ) : ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
  DFP.twoStepSequence (evenMatrix j0) (oddMatrix j0)

/-- Both angles in cycle `j` equal `tau j0 j`. -/
def angleIncrement (j0 : ℕ) : ℕ → ℝ :=
  DFP.twoStepSequence (tau j0) (tau j0)

/-- The unreduced angles start at zero and add
the prescribed fixed increments. -/
def angle (j0 : ℕ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => angle j0 k + angleIncrement j0 k

/-- Even gradients have factor one and odd
gradients have the exponential feedback of their even boundary. -/
def zeta (j0 : ℕ) : ℕ → ℝ :=
  DFP.twoStepSequence (fun _ ↦ 1) (fun j ↦ multiplier j0 j (evenMatrix j0 j))

/-- Diagonal normalization of the independently
constructed raw even matrices. -/
def normalizedState (j0 j : ℕ) : ℝ × ℝ × ℝ :=
  coordinates (tau j0 j) (evenMatrix j0 j)

/-- The four entries of the initial matrix. -/
theorem initialMatrix_apply (t : ℝ) :
    initialMatrix t = !![9 / (4 * t ^ 2), 3 / (2 * t); 3 / (2 * t), 2] := by
  rw [initialMatrix, rawMatrix, RealSymmetric2.matrix_eq]
  simp only [Prod.fst, Prod.snd, div_div]

/-- The four entries of the initial inverse. -/
theorem initialInverseHessian_apply (t : ℝ) :
    initialInverseHessian t = !![(8 / 9) * t ^ 2, -(2 / 3) * t; -(2 / 3) * t, 1] := by
  rfl

/-- The raw recurrence starts at the fixed matrix. -/
theorem evenMatrix_zero (j0 : ℕ) : evenMatrix j0 0 = initialMatrix (tau j0 0) := by
  rfl

/-- The even boundary advances by the raw cycle. -/
theorem evenMatrix_succ (j0 j : ℕ) :
    evenMatrix j0 (j + 1) = cycleMatrix j0 j (evenMatrix j0 j) := by
  rfl

/-- The actual even state uses the current
prescribed diagonal scale, so its first coordinate is the scaled first diagonal entry. -/
theorem normalizedState_apply (j0 j : ℕ) :
    normalizedState j0 j =
      (tau j0 j ^ 2 * evenMatrix j0 j 0 0,
        tau j0 j * evenMatrix j0 j 0 1, evenMatrix j0 j 1 1) := by
  rfl

/-- The two phases of the interleaved matrices. -/
theorem matrix_phases (j0 j : ℕ) :
    matrix j0 (2 * j) = evenMatrix j0 j ∧
      matrix j0 (2 * j + 1) = oddMatrix j0 j := by
  simp only [matrix, DFP.twoStepSequence_even, DFP.twoStepSequence_odd, and_self]

/-- The fixed factors at both cycle phases. -/
theorem zeta_phases (j0 j : ℕ) :
    zeta j0 (2 * j) = 1 ∧
      zeta j0 (2 * j + 1) = multiplier j0 j (evenMatrix j0 j) := by
  simp only [zeta, DFP.twoStepSequence_even, DFP.twoStepSequence_odd, and_self]

/-- The initial angle fixes the initial polar frame. -/
theorem angle_zero (j0 : ℕ) : angle j0 0 = 0 := by
  rfl

/-- Consecutive unreduced angles add the prescribed increment. -/
theorem angle_succ (j0 k : ℕ) :
    angle j0 (k + 1) = angle j0 k + angleIncrement j0 k := by
  rfl

/-- The angular scale is exactly `N_j^(-2/3)`. -/
theorem tau_formula (j0 j : ℕ) :
    tau j0 j = (((j0 + j : ℕ) : ℝ)) ^ (-(2 / 3 : ℝ)) := by
  rfl

/-- A positive starting index gives positive scales. -/
theorem tau_pos {j0 : ℕ} (hj0 : 0 < j0) (j : ℕ) : 0 < tau j0 j := by
  exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.add_pos_left hj0 j)) _

/-- At a positive starting index, successive angular scales have the ratio for decay
exponent `2/3` and the current reciprocal index. -/
theorem tau_succ {j0 : ℕ} (hj0 : 0 < j0) (j : ℕ) :
    tau j0 (j + 1) = tau j0 j * scaleRatio (2 / 3) (inverseIndex j0 j) := by
  have hn : 0 < ((j0 + j : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.add_pos_left hj0 j)
  have hnext : ((j0 + (j + 1) : ℕ) : ℝ) =
      ((j0 + j : ℕ) : ℝ) * (1 + inverseIndex j0 j) := by
    rw [inverseIndex, ← Nat.add_assoc, Nat.cast_add, Nat.cast_one, mul_add, mul_one,
      mul_inv_cancel₀ hn.ne']
  have hfactor : 0 < 1 + inverseIndex j0 j := by
    unfold inverseIndex
    positivity
  rw [scaleRatio_eq_rpow (2 / 3) _ hfactor]
  simpa only [tau, hnext] using Real.mul_rpow (z := -(2 / 3 : ℝ)) hn.le hfactor.le

/-- The raw multiplier has the exact fixed
exponential formula and is strictly positive. -/
theorem multiplier_formula (j0 j : ℕ) (Z : Matrix (Fin 2) (Fin 2) ℝ) :
    multiplier j0 j Z = Real.exp
        (-EqualAngleCycle.gain (tau j0 j ^ 2 * Z 0 0) / (((j0 + j : ℕ) : ℝ))) ∧
      0 < multiplier j0 j Z := by
  constructor
  · simp only [multiplier, feedback, inverseIndex, div_eq_mul_inv, neg_mul, mul_neg, mul_comm]
  · exact Real.exp_pos _

/-- The displayed initial matrices are inverses
at every nonzero angular scale. -/
theorem initialMatrix_inverse {t : ℝ} (ht : t ≠ 0) :
    (initialMatrix t)⁻¹ = initialInverseHessian t := by
  apply Matrix.inv_eq_right_inv
  rw [initialMatrix_apply, initialInverseHessian_apply]
  ext i j
  fin_cases i
  · fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
      field_simp
      ring
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
      field_simp
      ring
  · fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
      field_simp
      ring
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
      field_simp
      ring

/-- The prescribed initial state is symmetric. -/
theorem initialMatrix_isHermitian (t : ℝ) : (initialMatrix t).IsHermitian := by
  rw [initialMatrix, rawMatrix]
  exact RealSymmetric2.matrix_isHermitian _ _ _

/-- Every recursively constructed even matrix
is symmetric, independently of stage feasibility. -/
theorem evenMatrix_isHermitian (j0 j : ℕ) : (evenMatrix j0 j).IsHermitian := by
  induction j with
  | zero => exact initialMatrix_isHermitian _
  | succ j hj =>
    exact DFP.Polar.matrixStep_isHermitian _ _ _ _
      (DFP.Polar.matrixStep_isHermitian _ _ _ _ hj)

/-- At a positive starting index, the fixed
initial inverse and the normalized diagonal are exactly as prescribed. -/
theorem initialData {j0 : ℕ} (hj0 : 0 < j0) :
    (evenMatrix j0 0)⁻¹ = initialInverseHessian (tau j0 0) ∧
      normalizedState j0 0 = (9 / 4, 3 / 2, 2) := by
  have ht := (tau_pos hj0 0).ne'
  constructor
  · exact initialMatrix_inverse ht
  · rw [normalizedState, evenMatrix_zero, initialMatrix]
    exact coordinates_rawMatrix _ _ ht

/-- At a positive starting index, reconstructing the normalized two-stage update of a
symmetric input at the current scale gives the raw cycle matrix. -/
theorem recoverTwoStep {j0 : ℕ} (hj0 : 0 < j0) (j : ℕ)
    (Z : Matrix (Fin 2) (Fin 2) ℝ) (hZ : Z.IsHermitian) :
    rawMatrix (tau j0 j)
      (twoStep 1 1 EqualAngleCycle.gain
        (tau j0 j) (inverseIndex j0 j) (coordinates (tau j0 j) Z)) =
      cycleMatrix j0 j Z := by
  have hτ := tau_pos hj0 j
  have hstep : coordinates (tau j0 j) (cycleMatrix j0 j Z) =
      twoStep 1 1 EqualAngleCycle.gain (tau j0 j) (inverseIndex j0 j)
        (coordinates (tau j0 j) Z) :=
    coordinates_twoStep EqualAngleCycle.gain _ _ Z hτ hZ
  have hmiddle := DFP.Polar.matrixStep_isHermitian Z (tau j0 j) 1 (multiplier j0 j Z) hZ
  have hcycle : (cycleMatrix j0 j Z).IsHermitian :=
    DFP.Polar.matrixStep_isHermitian _ (tau j0 j) (multiplier j0 j Z) 1 hmiddle
  rw [← hstep, rawMatrix_coordinates _ _ hτ.ne' hcycle]

/-- At a positive starting index, normalizing the raw cycle of a symmetric matrix at the
next angular scale gives the cycle map with unit angle factors. -/
theorem normalizedCycle {j0 : ℕ} (hj0 : 0 < j0) (j : ℕ)
    (Z : Matrix (Fin 2) (Fin 2) ℝ) (hZ : Z.IsHermitian) :
    coordinates (tau j0 (j + 1)) (cycleMatrix j0 j Z) =
      cycleMap (2 / 3) 1 1 EqualAngleCycle.gain
        (tau j0 j) (inverseIndex j0 j) (coordinates (tau j0 j) Z) := by
  have hstep : coordinates (tau j0 j) (cycleMatrix j0 j Z) =
      twoStep 1 1 EqualAngleCycle.gain (tau j0 j) (inverseIndex j0 j)
        (coordinates (tau j0 j) Z) :=
    coordinates_twoStep EqualAngleCycle.gain _ _ Z (tau_pos hj0 j) hZ
  rw [cycleMap, ← hstep, rescale_coordinates, tau_succ hj0 j,
    mul_comm (tau j0 j) (scaleRatio (2 / 3) (inverseIndex j0 j))]

/-- At a positive starting index, the normalized even states advance by the exact
equal-angle cycle map with decay exponent `2/3`. -/
theorem normalizedState_succ {j0 : ℕ} (hj0 : 0 < j0) (j : ℕ) :
    normalizedState j0 (j + 1) =
      cycleMap (2 / 3) 1 1 EqualAngleCycle.gain
        (tau j0 j) (inverseIndex j0 j) (normalizedState j0 j) := by
  exact normalizedCycle hj0 j (evenMatrix j0 j) (evenMatrix_isHermitian j0 j)

/-- The two prescribed angle increments are equal. -/
theorem angleIncrement_phases (j0 j : ℕ) :
    angleIncrement j0 (2 * j) = tau j0 j ∧
      angleIncrement j0 (2 * j + 1) = tau j0 j := by
  simp only [angleIncrement, DFP.twoStepSequence_even, DFP.twoStepSequence_odd, and_self]

/-- All consecutive matrices satisfy the raw
polar DFP update with the actual fixed angles and feedback factors. -/
theorem matrix_step (j0 k : ℕ) :
    matrix j0 (k + 1) = DFP.Polar.matrixStep (matrix j0 k) (angleIncrement j0 k)
      (zeta j0 k) (zeta j0 (k + 1)) := by
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · simp only [matrix, angleIncrement, zeta,
      DFP.twoStepSequence_even, DFP.twoStepSequence_odd, oddMatrix]
  · have hindex : 2 * j + 1 + 1 = 2 * (j + 1) := by omega
    rw [hindex]
    simp only [matrix, angleIncrement, zeta,
      DFP.twoStepSequence_even, DFP.twoStepSequence_odd, evenMatrix, cycleMatrix, oddMatrix]

end DFP.Polar.EqualAngleRecurrence

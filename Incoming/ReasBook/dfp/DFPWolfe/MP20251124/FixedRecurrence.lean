/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
-/
module

public import ReasLib.Optimization.DFP.Polar.EqualAngleRecurrence

/-!
# Fixed polar recurrence and cycle

The prescribed equal-angle recurrence of ReasBook is expressed through the shared
polar DFP declarations. The source parameter `β = 1/2` corresponds to the angular
decay exponent `p = 1 / (1 + β) = 2/3`.
-/

open scoped Matrix
open DFP.Polar.EqualAngleRecurrence DFP.Polar.Normalized.AngularScale

/- Helper for `eq:fixed-data`: the prescribed common angle in cycle `j`. -/
#check (_root_.DFP.Polar.EqualAngleRecurrence.tau :
    ℕ → ℕ → ℝ)

/- Helper for `eq:fixed-data`: the independent inverse index of the cycle. -/
#check (_root_.DFP.Polar.EqualAngleRecurrence.inverseIndex :
    ℕ → ℕ → ℝ)

/- Helper for `eq:fixed-feedback`: the fixed manuscript feedback gain. -/
#check (_root_.DFP.Polar.EqualAngleCycle.gain :
    ℝ → ℝ)

/- Helper for `eq:fixed-initial`: the prescribed initial polar Hessian matrix. -/
#check (_root_.DFP.Polar.EqualAngleRecurrence.initialMatrix :
    ℝ → Matrix (Fin 2) (Fin 2) ℝ)

/- Helper for `eq:fixed-initial`: the prescribed initial inverse Hessian. -/
#check (_root_.DFP.Polar.EqualAngleRecurrence.initialInverseHessian :
    ℝ → Matrix (Fin 2) (Fin 2) ℝ)

/- Helper for `eq:fixed-feedback`: feedback is evaluated on the even raw
matrix at the beginning of the cycle and is shared by both stages. -/
#check (_root_.DFP.Polar.EqualAngleRecurrence.multiplier :
    ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℝ → ℝ)

/- Helper for `eq:fixed-update`: the two actual raw polar updates with equal
angles and the same intermediate gradient factor. -/
#check (_root_.DFP.Polar.EqualAngleRecurrence.cycleMatrix :
    ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ)

/- Helper for `eq:fixed-update`: the fixed even matrices are defined by the
raw two-stage recurrence, without a feasibility or trajectory assumption. -/
#check (_root_.DFP.Polar.EqualAngleRecurrence.evenMatrix :
    ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℝ)

/- Helper for `eq:fixed-update`: the intermediate matrix is the first raw stage. -/
#check (_root_.DFP.Polar.EqualAngleRecurrence.oddMatrix :
    ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℝ)

/- Helper for `eq:fixed-update`: interleaving the two phases gives all raw matrices. -/
#check (_root_.DFP.Polar.EqualAngleRecurrence.matrix :
    ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℝ)

/- Helper for `eq:fixed-data`: both angles in cycle `j` equal `tau j0 j`. -/
#check (_root_.DFP.Polar.EqualAngleRecurrence.angleIncrement :
    ℕ → ℕ → ℝ)

/- Helper for `eq:fixed-data`: the unreduced angles start at zero and add
the prescribed fixed increments. -/
#check (_root_.DFP.Polar.EqualAngleRecurrence.angle :
    ℕ → ℕ → ℝ)

/- Helper for `eq:fixed-feedback`: even gradients have factor one and odd
gradients have the exponential feedback of their even boundary. -/
#check (_root_.DFP.Polar.EqualAngleRecurrence.zeta :
    ℕ → ℕ → ℝ)

/- Helper for `lem:fixed-cycle`: diagonal normalization of the independently
constructed raw even matrices. -/
#check (_root_.DFP.Polar.EqualAngleRecurrence.normalizedState :
    ℕ → ℕ → ℝ × ℝ × ℝ)

/- Helper for `eq:fixed-feedback`: the public formula for the fixed gain. -/
#check (_root_.DFP.Polar.EqualAngleCycle.gain_formula :
    ∀ (γ : ℝ),
      DFP.Polar.EqualAngleCycle.gain γ = 3 / (4 * γ * Real.sqrt (1 - 2 / γ)))

/- Helper for `eq:fixed-initial`: the four entries of the initial matrix. -/
#check (_root_.DFP.Polar.EqualAngleRecurrence.initialMatrix_apply :
    ∀ (t : ℝ),
      initialMatrix t = !![9 / (4 * t ^ 2), 3 / (2 * t); 3 / (2 * t), 2])

/- Helper for `eq:fixed-initial`: the four entries of the initial inverse. -/
#check (_root_.DFP.Polar.EqualAngleRecurrence.initialInverseHessian_apply :
    ∀ (t : ℝ),
      initialInverseHessian t = !![(8 / 9) * t ^ 2, -(2 / 3) * t; -(2 / 3) * t, 1])

/- Helper for `eq:fixed-initial`: the raw recurrence starts at the fixed matrix. -/
#check (_root_.DFP.Polar.EqualAngleRecurrence.evenMatrix_zero :
    ∀ (j0 : ℕ),
      evenMatrix j0 0 = initialMatrix (tau j0 0))

/- Helper for `eq:fixed-update`: the even boundary advances by the raw cycle. -/
#check (_root_.DFP.Polar.EqualAngleRecurrence.evenMatrix_succ :
    ∀ (j0 j : ℕ),
      evenMatrix j0 (j + 1) = cycleMatrix j0 j (evenMatrix j0 j))

/- Helper for `lem:fixed-cycle`: the actual even state uses the current
prescribed diagonal scale, so its first coordinate is the source γ. -/
#check (_root_.DFP.Polar.EqualAngleRecurrence.normalizedState_apply :
    ∀ (j0 j : ℕ),
      normalizedState j0 j =
        (tau j0 j ^ 2 * evenMatrix j0 j 0 0,
          tau j0 j * evenMatrix j0 j 0 1, evenMatrix j0 j 1 1))

/- Helper for `eq:fixed-update`: the two phases of the interleaved matrices. -/
#check (_root_.DFP.Polar.EqualAngleRecurrence.matrix_phases :
    ∀ (j0 j : ℕ),
      matrix j0 (2 * j) = evenMatrix j0 j ∧
        matrix j0 (2 * j + 1) = oddMatrix j0 j)

/- Helper for `eq:fixed-feedback`: the fixed factors at both cycle phases. -/
#check (_root_.DFP.Polar.EqualAngleRecurrence.zeta_phases :
    ∀ (j0 j : ℕ),
      zeta j0 (2 * j) = 1 ∧
        zeta j0 (2 * j + 1) = multiplier j0 j (evenMatrix j0 j))

/- Helper for `eq:fixed-data`: the initial angle fixes the initial polar frame. -/
#check (_root_.DFP.Polar.EqualAngleRecurrence.angle_zero :
    ∀ (j0 : ℕ),
      angle j0 0 = 0)

/- Helper for `eq:fixed-data`: consecutive unreduced angles add the prescribed increment. -/
#check (_root_.DFP.Polar.EqualAngleRecurrence.angle_succ :
    ∀ (j0 k : ℕ),
      angle j0 (k + 1) = angle j0 k + angleIncrement j0 k)

/- Helper for `eq:fixed-data`: the angular scale is exactly `N_j^(-2/3)`. -/
#check (_root_.DFP.Polar.EqualAngleRecurrence.tau_formula :
    ∀ (j0 j : ℕ),
      tau j0 j = (((j0 + j : ℕ) : ℝ)) ^ (-(2 / 3 : ℝ)))

/- Helper for `eq:fixed-data`: a positive starting index gives positive scales. -/
#check (_root_.DFP.Polar.EqualAngleRecurrence.tau_pos :
    ∀ {j0 : ℕ} (hj0 : 0 < j0) (j : ℕ),
      0 < tau j0 j)

/- Helper for `eq:fixed-data`: the change of scale is precisely the factor
used by the normalized map. The source parameter is `β = 1/2` and
AngularScale uses the decay exponent `p = 1 / (1 + β) = 2/3`. -/
#check (_root_.DFP.Polar.EqualAngleRecurrence.tau_succ :
    ∀ {j0 : ℕ} (hj0 : 0 < j0) (j : ℕ),
      tau j0 (j + 1) = tau j0 j * scaleRatio (2 / 3) (inverseIndex j0 j))

/- Helper for `eq:fixed-feedback`: the raw multiplier has the exact fixed
exponential formula and is strictly positive. -/
#check (_root_.DFP.Polar.EqualAngleRecurrence.multiplier_formula :
    ∀ (j0 j : ℕ) (Z : Matrix (Fin 2) (Fin 2) ℝ),
      multiplier j0 j Z = Real.exp
          (-DFP.Polar.EqualAngleCycle.gain (tau j0 j ^ 2 * Z 0 0) / (((j0 + j : ℕ) : ℝ))) ∧
        0 < multiplier j0 j Z)

/- Helper for `eq:fixed-initial`: the displayed initial matrices are inverses
at every nonzero angular scale. -/
#check (_root_.DFP.Polar.EqualAngleRecurrence.initialMatrix_inverse :
    ∀ {t : ℝ} (ht : t ≠ 0),
      (initialMatrix t)⁻¹ = initialInverseHessian t)

/- Helper for `eq:fixed-initial`: the prescribed initial state is symmetric. -/
#check (_root_.DFP.Polar.EqualAngleRecurrence.initialMatrix_isHermitian :
    ∀ (t : ℝ),
      (initialMatrix t).IsHermitian)

/- Helper for `eq:fixed-update`: every recursively constructed even matrix
is symmetric, independently of stage feasibility. -/
#check (_root_.DFP.Polar.EqualAngleRecurrence.evenMatrix_isHermitian :
    ∀ (j0 j : ℕ),
      (evenMatrix j0 j).IsHermitian)

/- Helper for `eq:fixed-initial`: at a positive starting index, the fixed
initial inverse and the normalized diagonal are exactly as prescribed. -/
#check (_root_.DFP.Polar.EqualAngleRecurrence.initialData :
    ∀ {j0 : ℕ} (hj0 : 0 < j0),
      (evenMatrix j0 0)⁻¹ = initialInverseHessian (tau j0 0) ∧
        normalizedState j0 0 = (9 / 4, 3 / 2, 2))

/- Helper for `lem:fixed-cycle`: inverse normalization recovers any symmetric
raw matrix at a nonzero scale. -/
#check (_root_.DFP.Polar.Normalized.AngularScale.rawMatrix_coordinates :
    ∀ (t : ℝ) (Z : Matrix (Fin 2) (Fin 2) ℝ),
      t ≠ 0 → Z.IsHermitian → rawMatrix t (coordinates t Z) = Z)

/- Helper for `lem:fixed-cycle`: before changing scale, the normalized
fixed two-stage map recovers the actual raw two-stage update. -/
#check (_root_.DFP.Polar.EqualAngleRecurrence.recoverTwoStep :
    ∀ {j0 : ℕ} (hj0 : 0 < j0) (j : ℕ) (Z : Matrix (Fin 2) (Fin 2) ℝ) (hZ : Z.IsHermitian),
      rawMatrix (tau j0 j)
        (twoStep 1 1 DFP.Polar.EqualAngleCycle.gain
          (tau j0 j) (inverseIndex j0 j) (coordinates (tau j0 j) Z)) =
        cycleMatrix j0 j Z)

/- Helper for `lem:fixed-cycle`: changing to the next prescribed scale makes
one actual fixed raw cycle exactly the normalized map with unit angle factors. -/
#check (_root_.DFP.Polar.EqualAngleRecurrence.normalizedCycle :
    ∀ {j0 : ℕ} (hj0 : 0 < j0) (j : ℕ) (Z : Matrix (Fin 2) (Fin 2) ℝ) (hZ : Z.IsHermitian),
      coordinates (tau j0 (j + 1)) (cycleMatrix j0 j Z) =
        cycleMap (2 / 3) 1 1 DFP.Polar.EqualAngleCycle.gain
          (tau j0 j) (inverseIndex j0 j) (coordinates (tau j0 j) Z))

/- dfp | Fixed polar recurrence and cycle | DFPWolfe.MP20251124.FixedRecurrence
Helper for `lem:fixed-cycle`: the normalized states of the actual raw
recurrence satisfy the exact manuscript two-parameter map at every cycle. -/
#check (_root_.DFP.Polar.EqualAngleRecurrence.normalizedState_succ :
    ∀ {j0 : ℕ} (hj0 : 0 < j0) (j : ℕ),
      normalizedState j0 (j + 1) =
        cycleMap (2 / 3) 1 1 DFP.Polar.EqualAngleCycle.gain
          (tau j0 j) (inverseIndex j0 j) (normalizedState j0 j))

/- Helper for `eq:fixed-data`: the two prescribed angle increments are equal. -/
#check (_root_.DFP.Polar.EqualAngleRecurrence.angleIncrement_phases :
    ∀ (j0 j : ℕ),
      angleIncrement j0 (2 * j) = tau j0 j ∧
        angleIncrement j0 (2 * j + 1) = tau j0 j)

/- Helper for `eq:fixed-update`: all consecutive matrices satisfy the raw
polar DFP update with the actual fixed angles and feedback factors. -/
#check (_root_.DFP.Polar.EqualAngleRecurrence.matrix_step :
    ∀ (j0 k : ℕ),
      matrix j0 (k + 1) = DFP.Polar.matrixStep (matrix j0 k) (angleIncrement j0 k)
        (zeta j0 k) (zeta j0 (k + 1)))

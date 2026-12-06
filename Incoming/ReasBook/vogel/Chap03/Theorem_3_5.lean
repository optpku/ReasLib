/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

import ReasLib.Optimization.Algorithms.GradientDescent.AffineQuadraticRate

/-!
# Steepest descent with exact line search

For a positive-definite affine quadratic, the energy error decays geometrically
under a positive exact line-search schedule, and the iterates converge to the
quadratic minimizer. The companion checks record the energy identities and
step bounds used in these results.
-/

open GradientDescent
open Matrix.QuadraticError (displacement energyNorm)

universe u

/- vogel | Chap03.Theorem_3_5 | ComputationalMethodsInverseProblems_Vogel_2002.Chap03.Theorem_3_5
Geometric energy bound for positive exact line search. -/
#check (@_root_.GradientDescent.Quadratic.energyNorm_iterates_le :
  ∀ {n : Type u} [Fintype n] [DecidableEq n]
    (c : ℝ) (b : EuclideanSpace ℝ n) (A : Matrix n n ℝ) [Nonempty n] (hA : A.PosDef)
    (τ : ℕ → ℝ) (f0 : EuclideanSpace ℝ n)
    (hτ : IsPositiveExactLineSearch (quadraticObjective A b c) τ f0)
    (v : ℕ),
    energyNorm A b hA (gradient_method (quadraticObjective A b c) τ f0 v) ≤
      (((A.posDefConditionNumber hA) - 1) / ((A.posDefConditionNumber hA) + 1)) ^ v *
        energyNorm A b hA f0)

/- SteepestDescent.tendsto_minimizer -/
#check (@_root_.GradientDescent.Quadratic.tendsto_quadraticMinimizer :
  ∀ {n : Type u} [Fintype n] [DecidableEq n]
    (c : ℝ) (b : EuclideanSpace ℝ n) (A : Matrix n n ℝ) (hA : A.PosDef)
    (τ : ℕ → ℝ) (f0 : EuclideanSpace ℝ n)
    (hτ : IsPositiveExactLineSearch (quadraticObjective A b c) τ f0),
    Filter.Tendsto (gradient_method (quadraticObjective A b c) τ f0) Filter.atTop
      (nhds (A.quadraticMinimizer b)))

section

variable {n : Type u} [Fintype n]

/- SteepestDescent.update_eq_add_smul_direction -/
#check (_root_.GradientDescent.update_apply :
  ∀ (J : EuclideanSpace ℝ n → ℝ) (τ : ℝ) (f : EuclideanSpace ℝ n),
    update J τ f = f + τ • direction J f)

/- SteepestDescent.profileDirection_apply_eq_update -/
#check (_root_.GradientDescent.profile_apply_eq_update :
  ∀ (J : EuclideanSpace ℝ n → ℝ) (f : EuclideanSpace ℝ n) (τ : ℝ),
    LineSearch.profile J f (direction J f) τ = J (update J τ f))

end

/- SteepestDescent.gradient_eq_errorImage -/
#check (@_root_.Matrix.QuadraticError.gradient_eq_action_displacement :
  ∀ {n : Type u} [Fintype n] [DecidableEq n]
    (c : ℝ) (b : EuclideanSpace ℝ n) (A : Matrix n n ℝ) (hA : A.PosDef)
    (f : EuclideanSpace ℝ n),
    gradient (quadraticObjective A b c) f =
      A.toEuclideanLin (displacement A b f))

/- SteepestDescent.quadraticGap_eq_half_energyNormError_sq -/
#check (@_root_.Matrix.QuadraticError.objective_eq_min_add_half_energyNorm_sq :
  ∀ {n : Type u} [Fintype n] [DecidableEq n]
    (c : ℝ) (b : EuclideanSpace ℝ n) (A : Matrix n n ℝ) (hA : A.PosDef)
    (f : EuclideanSpace ℝ n),
    quadraticObjective A b c f =
      quadraticObjective A b c (A.quadraticMinimizer b) +
        (1 / 2 : ℝ) * (energyNorm A b hA f) ^ 2)

/- SteepestDescent.normError_le_invSqrtSpectralInf_mul_energyNormError -/
#check (@_root_.Matrix.QuadraticError.norm_displacement_le_inv_sqrt_mul_energyNorm :
  ∀ {n : Type u} [Fintype n] [DecidableEq n]
    (b : EuclideanSpace ℝ n) (A : Matrix n n ℝ) [Nonempty n] (hA : A.PosDef)
    (f : EuclideanSpace ℝ n),
    ‖displacement A b f‖ ≤
      (Real.sqrt (sInf (spectrum ℝ A)))⁻¹ * energyNorm A b hA f)

/- SteepestDescent.candidateExactStep_energyNormSq_eq_drop -/
#check (@_root_.GradientDescent.Quadratic.closedFormStep_energyNorm_sq_eq_sub :
  ∀ {n : Type u} [Fintype n] [DecidableEq n]
    (c : ℝ) (b : EuclideanSpace ℝ n) (A : Matrix n n ℝ) (hA : A.PosDef)
    (f : EuclideanSpace ℝ n),
    let g := b + A.toEuclideanLin f
    let αStar := ‖g‖ ^ 2 / inner ℝ (A.toEuclideanLin g) g
    (energyNorm A b hA (update (quadraticObjective A b c) αStar f)) ^ 2 =
      (energyNorm A b hA f) ^ 2 - ‖g‖ ^ 4 / inner ℝ (A.toEuclideanLin g) g)

/- SteepestDescent.invErrorImageInner_eq_energyNormSq -/
#check (@_root_.Matrix.QuadraticError.inverse_image_inner_eq_energyNorm_sq :
  ∀ {n : Type u} [Fintype n] [DecidableEq n]
    (b : EuclideanSpace ℝ n) (A : Matrix n n ℝ) (hA : A.PosDef)
    (f : EuclideanSpace ℝ n),
    inner ℝ
      ((A⁻¹).toEuclideanLin (A.toEuclideanLin (displacement A b f)))
      (A.toEuclideanLin (displacement A b f)) =
      (energyNorm A b hA f) ^ 2)

/- SteepestDescent.comparisonStep_energyNormSq_le_spectralRatioSq -/
#check (@_root_.GradientDescent.Quadratic.fixedStep_energyNorm_sq_le :
  ∀ {n : Type u} [Fintype n] [DecidableEq n]
    (c : ℝ) (b : EuclideanSpace ℝ n) (A : Matrix n n ℝ) [Nonempty n] (hA : A.PosDef)
    (f : EuclideanSpace ℝ n),
    (energyNorm A b hA
        (update (quadraticObjective A b c)
          ((2 : ℝ) / (Matrix.lambdaMin A + Matrix.lambdaMax A)) f)) ^ 2 ≤
      ((((Matrix.lambdaMax A - Matrix.lambdaMin A) /
          (Matrix.lambdaMax A + Matrix.lambdaMin A)) ^ 2)) *
        (energyNorm A b hA f) ^ 2)

/- SteepestDescent.candidateExactStep_energyNormSq_le_conditionRatioSq -/
#check (@_root_.GradientDescent.Quadratic.closedFormStep_energyNorm_sq_le :
  ∀ {n : Type u} [Fintype n] [DecidableEq n]
    (c : ℝ) (b : EuclideanSpace ℝ n) (A : Matrix n n ℝ) [Nonempty n] (hA : A.PosDef)
    (f : EuclideanSpace ℝ n),
    let g := b + A.toEuclideanLin f
    let αStar := ‖g‖ ^ 2 / inner ℝ (A.toEuclideanLin g) g
    (energyNorm A b hA (update (quadraticObjective A b c) αStar f)) ^ 2 ≤
      ((((A.posDefConditionNumber hA) - 1) / ((A.posDefConditionNumber hA) + 1)) ^ 2) *
        (energyNorm A b hA f) ^ 2)

/- SteepestDescent.exactLineSearch_oneStep_energyNormError_le -/
#check (@_root_.GradientDescent.Quadratic.energyNorm_update_le_of_isMinOn :
  ∀ {n : Type u} [Fintype n] [DecidableEq n]
    (c : ℝ) (b : EuclideanSpace ℝ n) (A : Matrix n n ℝ) [Nonempty n] (hA : A.PosDef)
    (f : EuclideanSpace ℝ n) (α : ℝ)
    (hα : IsMinOn
      (LineSearch.profile
        (quadraticObjective A b c)
        f
        (direction (quadraticObjective A b c) f))
      (Set.Ioi (0 : ℝ))
      α),
    energyNorm A b hA (update (quadraticObjective A b c) α f) ≤
      (((A.posDefConditionNumber hA) - 1) / ((A.posDefConditionNumber hA) + 1)) *
        energyNorm A b hA f)

/- SteepestDescent.conditionRatio_nonneg_lt_one -/
#check (@_root_.Matrix.posDefConditionRatio_nonneg_lt_one :
  ∀ {n : Type u} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) [Nonempty n] (hA : A.PosDef),
    0 ≤ ((A.posDefConditionNumber hA - 1) / (A.posDefConditionNumber hA + 1)) ∧
      ((A.posDefConditionNumber hA - 1) / (A.posDefConditionNumber hA + 1)) < 1)

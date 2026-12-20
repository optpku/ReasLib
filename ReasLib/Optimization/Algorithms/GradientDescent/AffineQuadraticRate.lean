/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.GradientDescent.PositiveLineSearch
public import ReasLib.Analysis.Matrix.QuadraticError
public import ReasLib.Analysis.Matrix.SingularConditionNumber
public import ReasLib.Analysis.Matrix.SpectrumExtrema
import ReasLib.Optimization.LineSearch.QuadraticAffine
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gradient descent rates for positive-definite affine quadratics

The closed-form gradient step has an exact squared energy decrease. Comparing
with a fixed spectral step gives a condition-number contraction for positive
exact line search, a geometric energy bound, and convergence to the minimizer.
-/

public section

open Filter
open Matrix.QuadraticError (displacement displacement_eq_sub energyNorm energyNorm_eq
  gradient_eq_action_displacement inverse_image_inner_eq_energyNorm_sq
  norm_displacement_le_inv_sqrt_mul_energyNorm objective_eq_min_add_half_energyNorm_sq)

namespace GradientDescent.Quadratic

universe u

variable {n : Type u} [Fintype n] [DecidableEq n]

/-- For a positive-definite affine quadratic, the closed-form gradient step decreases
squared energy error by the fourth power of the gradient norm divided by the matrix
quadratic form at the gradient. Both the step and the decrease are zero at stationarity. -/
theorem closedFormStep_energyNorm_sq_eq_sub
    (c : ℝ) (b : EuclideanSpace ℝ n) (A : Matrix n n ℝ) (hA : A.PosDef)
    (f : EuclideanSpace ℝ n) :
    let g := b + A.toEuclideanLin f
    let αStar := ‖g‖ ^ 2 / inner ℝ (A.toEuclideanLin g) g
    (energyNorm A b hA (update (quadraticObjective A b c) αStar f)) ^ 2 =
      (energyNorm A b hA f) ^ 2 - ‖g‖ ^ 4 / inner ℝ (A.toEuclideanLin g) g := by
  -- Split off the zero-gradient branch so that all division terms collapse definitionally.
  dsimp
  set g : EuclideanSpace ℝ n := b + A.toEuclideanLin f
  set αStar : ℝ := ‖g‖ ^ 2 / inner ℝ (A.toEuclideanLin g) g
  by_cases hg : g = 0
  · -- When `g = 0`, the candidate step is `0` and the update is the identity.
    have hgrad_zero : gradient (quadraticObjective A b c) f = 0 := by
      rw [gradient_quadraticObjective A b c (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian),
        add_comm]
      exact hg
    rw [update_eq_sub_smul_gradient, hgrad_zero]
    simp [hg]
  · -- In the nonzero branch, evaluate the profile at `αStar` and compare quadratic gaps.
    have hden_pos : 0 < inner ℝ (A.toEuclideanLin g) g := hA.inner_toEuclideanLin_self_pos hg
    have hden_ne : inner ℝ (A.toEuclideanLin g) g ≠ 0 := hden_pos.ne'
    have hprofile_eval :
        quadraticObjective A b c (update (quadraticObjective A b c) αStar f) =
          quadraticObjective A b c f - αStar * ‖g‖ ^ 2 +
            (1 / 2 : ℝ) * αStar ^ 2 * inner ℝ (A.toEuclideanLin g) g := by
      -- Rewrite the update as the line-search profile along the negative gradient.
      calc
        quadraticObjective A b c (update (quadraticObjective A b c) αStar f) =
            LineSearch.profile (quadraticObjective A b c) f (-g) αStar := by
              rw [LineSearch.profile_apply, update_eq_sub_smul_gradient,
                gradient_quadraticObjective A b c
                  (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian) f]
              simp [g, sub_eq_add_neg, add_comm (A.toEuclideanLin f) b]
        _ = quadraticObjective A b c f - αStar * ‖g‖ ^ 2 +
              (1 / 2 : ℝ) * αStar ^ 2 * inner ℝ (A.toEuclideanLin g) g := by
              simpa [g, αStar] using
                congrArg (fun φ : ℝ → ℝ => φ αStar)
                  (LineSearch.profile_quadraticObjective_negGradient A b c
                    (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian) f)
    have hprofile_drop :
        quadraticObjective A b c (update (quadraticObjective A b c) αStar f) =
          quadraticObjective A b c f -
            (1 / 2 : ℝ) * (‖g‖ ^ 4 / inner ℝ (A.toEuclideanLin g) g) := by
      -- Substitute the explicit candidate step and simplify the resulting rational expression.
      simp [αStar] at hprofile_eval ⊢
      field_simp [hden_ne, pow_two] at hprofile_eval ⊢
      nlinarith
    have hgap_update :=
      objective_eq_min_add_half_energyNorm_sq c b A hA
        (update (quadraticObjective A b c) αStar f)
    have hgap_f := objective_eq_min_add_half_energyNorm_sq c b A hA f
    -- The gap identity at `f` and at the updated point gives the claimed energy drop formula.
    nlinarith [hgap_update, hgap_f, hprofile_drop]

/-- The fixed step scales each minimizer-displacement coordinate in the orthonormal
eigenbasis by one minus the step size times the corresponding eigenvalue. -/
private theorem fixedStep_displacement_coord
    (c : ℝ) (b : EuclideanSpace ℝ n) (A : Matrix n n ℝ) [Nonempty n] (hA : A.PosDef)
    (f : EuclideanSpace ℝ n) (i : n) :
    let β : ℝ := (2 : ℝ) / (Matrix.lambdaMin A + Matrix.lambdaMax A)
    (hA.isHermitian.eigenvectorBasis.repr
      (displacement A b
        (update (quadraticObjective A b c) β f))) i =
      (1 - β * hA.isHermitian.eigenvalues i) *
        (hA.isHermitian.eigenvectorBasis.repr (displacement A b f) i) := by
  let β : ℝ := (2 : ℝ) / (Matrix.lambdaMin A + Matrix.lambdaMax A)
  let e : EuclideanSpace ℝ n := displacement A b f
  have herror_update :
      displacement A b (update (quadraticObjective A b c) β f) =
        e - β • A.toEuclideanLin e := by
    -- Rewrite the updated error through the gradient-image identity.
    rw [displacement_eq_sub, update_eq_sub_smul_gradient,
      gradient_eq_action_displacement c b A hA f]
    simp [e, displacement_eq_sub, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  -- Apply the eigenbasis coordinate map to the affine error update.
  calc
    (hA.isHermitian.eigenvectorBasis.repr
      (displacement A b (update (quadraticObjective A b c) β f))) i
        = ((hA.isHermitian.eigenvectorBasis.repr e) i) -
            β * ((hA.isHermitian.eigenvectorBasis.repr (A.toEuclideanLin e)) i) := by
            rw [herror_update]
            simp
    _ = ((hA.isHermitian.eigenvectorBasis.repr e) i) -
          β * (hA.isHermitian.eigenvalues i *
            ((hA.isHermitian.eigenvectorBasis.repr e) i)) := by
          rw [hA.isHermitian.repr_toEuclideanLin_apply]
    _ = (1 - β * hA.isHermitian.eigenvalues i) *
          (hA.isHermitian.eigenvectorBasis.repr e i) := by
          ring

/-- For a positive-definite matrix, the squared factor of the step
`2 / (λ_min + λ_max)` on any spectral coordinate is bounded by
`((λ_max - λ_min) / (λ_max + λ_min)) ^ 2`. -/
private theorem fixedStep_factor_sq_le
    (A : Matrix n n ℝ) [Nonempty n] (hA : A.PosDef) {lam : ℝ}
    (hlam_min : Matrix.lambdaMin A ≤ lam) (hlam_max : lam ≤ Matrix.lambdaMax A) :
    let β : ℝ := (2 : ℝ) / (Matrix.lambdaMin A + Matrix.lambdaMax A)
    (1 - β * lam) ^ 2 ≤
      (((Matrix.lambdaMax A - Matrix.lambdaMin A) /
        (Matrix.lambdaMax A + Matrix.lambdaMin A)) ^ 2) := by
  let m : ℝ := Matrix.lambdaMin A
  let M : ℝ := Matrix.lambdaMax A
  let β : ℝ := (2 : ℝ) / (m + M)
  have hm_pos : 0 < m := by
    simpa [m] using Matrix.lambdaMin_pos_of_posDef A hA
  have hM_pos : 0 < M := by
    simpa [M] using Matrix.lambdaMax_pos_of_posDef A hA
  have hden_pos : 0 < m + M := add_pos hm_pos hM_pos
  have hnum_sq :
      (m + M - 2 * lam) ^ 2 ≤ (M - m) ^ 2 := by
    have hlo : -(M - m) ≤ m + M - 2 * lam := by
      change m ≤ lam at hlam_min
      change lam ≤ M at hlam_max
      linarith
    have hhi : m + M - 2 * lam ≤ M - m := by
      change m ≤ lam at hlam_min
      linarith
    have habs := (abs_le.mpr ⟨hlo, hhi⟩)
    simpa only [sq_abs] using
      (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans habs)).2 habs
  have hdiv :
      (m + M - 2 * lam) ^ 2 / (m + M) ^ 2 ≤
        (M - m) ^ 2 / (m + M) ^ 2 := by
    exact div_le_div_of_nonneg_right hnum_sq (sq_nonneg (m + M))
  have hleft :
      (1 - β * lam) ^ 2 = (m + M - 2 * lam) ^ 2 / (m + M) ^ 2 := by
    have hbase : 1 - β * lam = (m + M - 2 * lam) / (m + M) := by
      dsimp [β]
      field_simp [hden_pos.ne']
    rw [hbase, div_pow]
  have hright :
      (((Matrix.lambdaMax A - Matrix.lambdaMin A) /
          (Matrix.lambdaMax A + Matrix.lambdaMin A)) ^ 2) =
        (M - m) ^ 2 / (m + M) ^ 2 := by
    simp [m, M, add_comm, div_pow]
  -- Normalize both sides to the same denominator and apply the interval inequality.
  have htarget :
      (1 - β * lam) ^ 2 ≤
        (((Matrix.lambdaMax A - Matrix.lambdaMin A) /
          (Matrix.lambdaMax A + Matrix.lambdaMin A)) ^ 2) := by
    rw [hleft, hright]
    exact hdiv
  simpa [β] using htarget

/-- The fixed step `2 / (λ_min + λ_max)` contracts the squared energy error of a
positive-definite affine quadratic by the factor `((λ_max - λ_min) / (λ_max + λ_min)) ^ 2`. -/
theorem fixedStep_energyNorm_sq_le
    (c : ℝ) (b : EuclideanSpace ℝ n) (A : Matrix n n ℝ) [Nonempty n] (hA : A.PosDef)
    (f : EuclideanSpace ℝ n) :
    (energyNorm A b hA
        (update (quadraticObjective A b c)
          ((2 : ℝ) / (Matrix.lambdaMin A + Matrix.lambdaMax A)) f)) ^ 2 ≤
      ((((Matrix.lambdaMax A - Matrix.lambdaMin A) /
          (Matrix.lambdaMax A + Matrix.lambdaMin A)) ^ 2)) *
        (energyNorm A b hA f) ^ 2 := by
  let β : ℝ := (2 : ℝ) / (Matrix.lambdaMin A + Matrix.lambdaMax A)
  let ρ : ℝ :=
    (Matrix.lambdaMax A - Matrix.lambdaMin A) /
      (Matrix.lambdaMax A + Matrix.lambdaMin A)
  let e : EuclideanSpace ℝ n := displacement A b f
  let e' : EuclideanSpace ℝ n :=
    displacement A b (update (quadraticObjective A b c) β f)
  have hsq (x : EuclideanSpace ℝ n) :
      (energyNorm A b hA x) ^ 2 =
        inner ℝ (A.toEuclideanLin (displacement A b x)) (displacement A b x) := by
    rw [energyNorm_eq, Matrix.energyNorm_eq_sqrt_energyInner, Matrix.energyInner_eq,
      Real.sq_sqrt (A.inner_toEuclideanLin_nonneg_of_posSemidef hA.posSemidef _)]
  -- Compare the eigenbasis expansion termwise using the sharp scalar interval bound.
  calc
    (energyNorm A b hA (update (quadraticObjective A b c) β f)) ^ 2
        = inner ℝ (A.toEuclideanLin e') e' := hsq _
    _ = ∑ i, hA.isHermitian.eigenvalues i *
          (hA.isHermitian.eigenvectorBasis.repr e' i) ^ 2 := by
          rw [hA.isHermitian.inner_toEuclideanLin_eq_sum_eigenvalues]
    _ = ∑ i, hA.isHermitian.eigenvalues i *
          (((1 - β * hA.isHermitian.eigenvalues i) *
              (hA.isHermitian.eigenvectorBasis.repr e i)) ^ 2) := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          rw [fixedStep_displacement_coord c b A hA f i]
    _ ≤ ∑ i, ρ ^ 2 *
          (hA.isHermitian.eigenvalues i *
            (hA.isHermitian.eigenvectorBasis.repr e i) ^ 2) := by
          refine Finset.sum_le_sum ?_
          intro i hi
          have hi_bounds :=
            Matrix.IsHermitian.eigenvalues_mem_Icc_spectralExtrema hA.isHermitian i
          have hi_nonneg :
              0 ≤ hA.isHermitian.eigenvalues i *
                (hA.isHermitian.eigenvectorBasis.repr e i) ^ 2 := by
            have heig_nonneg :
                0 ≤ hA.isHermitian.eigenvalues i := by
              exact le_trans (le_of_lt (Matrix.lambdaMin_pos_of_posDef A hA)) hi_bounds.1
            exact mul_nonneg heig_nonneg (sq_nonneg _)
          have hfactor :
              (1 - β * hA.isHermitian.eigenvalues i) ^ 2 ≤ ρ ^ 2 := by
            simpa [β, ρ] using
              fixedStep_factor_sq_le A hA hi_bounds.1 hi_bounds.2
          rw [mul_pow, mul_left_comm]
          exact mul_le_mul_of_nonneg_right hfactor hi_nonneg
    _ = ρ ^ 2 *
          ∑ i, hA.isHermitian.eigenvalues i *
            (hA.isHermitian.eigenvectorBasis.repr e i) ^ 2 := by
          rw [← Finset.mul_sum]
    _ = ρ ^ 2 * inner ℝ (A.toEuclideanLin e) e := by
          rw [← hA.isHermitian.inner_toEuclideanLin_eq_sum_eigenvalues]
    _ = ρ ^ 2 * (energyNorm A b hA f) ^ 2 := by
          rw [hsq f]
    _ = ((((Matrix.lambdaMax A - Matrix.lambdaMin A) /
            (Matrix.lambdaMax A + Matrix.lambdaMin A)) ^ 2)) *
          (energyNorm A b hA f) ^ 2 := by
          simp [ρ]

/-- The closed-form step for a positive-definite affine quadratic contracts squared energy
error by `((κ - 1) / (κ + 1)) ^ 2`, where `κ` is the condition number of the matrix. -/
theorem closedFormStep_energyNorm_sq_le
    (c : ℝ) (b : EuclideanSpace ℝ n) (A : Matrix n n ℝ) [Nonempty n] (hA : A.PosDef)
    (f : EuclideanSpace ℝ n) :
    let g := b + A.toEuclideanLin f
    let αStar := ‖g‖ ^ 2 / inner ℝ (A.toEuclideanLin g) g
    (energyNorm A b hA (update (quadraticObjective A b c) αStar f)) ^ 2 ≤
      ((((A.posDefConditionNumber hA) - 1) / ((A.posDefConditionNumber hA) + 1)) ^ 2) *
        (energyNorm A b hA f) ^ 2 := by
  let g : EuclideanSpace ℝ n := b + A.toEuclideanLin f
  let αStar : ℝ := ‖g‖ ^ 2 / inner ℝ (A.toEuclideanLin g) g
  let β : ℝ := (2 : ℝ) / (Matrix.lambdaMin A + Matrix.lambdaMax A)
  let ρ : ℝ :=
    (Matrix.lambdaMax A - Matrix.lambdaMin A) /
      (Matrix.lambdaMax A + Matrix.lambdaMin A)
  by_cases hg : g = 0
  · -- If the gradient vanishes, the current iterate is already the minimizer.
    have hgrad_zero : gradient (quadraticObjective A b c) f = 0 := by
      rw [gradient_quadraticObjective A b c (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian),
        add_comm]
      exact hg
    have herrorImage_zero :
        A.toEuclideanLin (displacement A b f) = 0 := by
      rw [← gradient_eq_action_displacement c b A hA f]
      exact hgrad_zero
    have henergy_sq_zero : (energyNorm A b hA f) ^ 2 = 0 := by
      have hbridge := inverse_image_inner_eq_energyNorm_sq b A hA f
      simpa [herrorImage_zero] using hbridge.symm
    have henergy_zero : energyNorm A b hA f = 0 := sq_eq_zero_iff.mp henergy_sq_zero
    dsimp only
    rw [update_eq_sub_smul_gradient, hgrad_zero, smul_zero, sub_zero, henergy_zero]
    simp
  · -- Otherwise the exact profile minimizer beats the positive comparison step `β`.
    have hupdate_eq (τ : ℝ) :
        update (quadraticObjective A b c) τ f = f + τ • (-g) := by
      -- Expose the update using the explicit negative-gradient direction `-g`.
      rw [update_eq_sub_smul_gradient,
        gradient_quadraticObjective A b c
          (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian) f]
      simp [g, sub_eq_add_neg, add_comm (A.toEuclideanLin f) b]
    have hβ_pos : 0 < β := by
      -- The comparison step uses the positive spectral denominator `λ_min(A) + λ_max(A)`.
      have hm_pos : 0 < Matrix.lambdaMin A := Matrix.lambdaMin_pos_of_posDef A hA
      have hM_pos : 0 < Matrix.lambdaMax A := Matrix.lambdaMax_pos_of_posDef A hA
      exact div_pos zero_lt_two (add_pos hm_pos hM_pos)
    have hαStar_min :
        IsMinOn (LineSearch.profile (quadraticObjective A b c) f (-g)) (Set.Ici (0 : ℝ))
          αStar :=
      LineSearch.isMinOn_profile_quadraticObjective_negGradient A b c hA f
    have hobjective_compare :
        quadraticObjective A b c (update (quadraticObjective A b c) αStar f) ≤
          quadraticObjective A b c (update (quadraticObjective A b c) β f) := by
      -- Evaluate the exact minimizer property at the positive comparison step `β`.
      rw [isMinOn_iff] at hαStar_min
      have hprofile_compare := hαStar_min β hβ_pos.le
      simpa [LineSearch.profile_apply, hupdate_eq αStar, hupdate_eq β] using hprofile_compare
    have hgap_αStar :=
      objective_eq_min_add_half_energyNorm_sq c b A hA
        (update (quadraticObjective A b c) αStar f)
    have hgap_β :=
      objective_eq_min_add_half_energyNorm_sq c b A hA
        (update (quadraticObjective A b c) β f)
    have hsq_compare :
        (energyNorm A b hA (update (quadraticObjective A b c) αStar f)) ^ 2 ≤
          (energyNorm A b hA (update (quadraticObjective A b c) β f)) ^ 2 := by
      -- Convert the objective comparison into a squared energy comparison.
      linarith [hobjective_compare, hgap_αStar, hgap_β]
    have hsq_beta :
        (energyNorm A b hA (update (quadraticObjective A b c) β f)) ^ 2 ≤
          (ρ ^ 2) * (energyNorm A b hA f) ^ 2 := by
      -- Apply the fixed-step spectral contraction at the comparison step `β`.
      simpa [β, ρ] using
        fixedStep_energyNorm_sq_le c b A hA f
    have hκ_eq :
        A.posDefConditionNumber hA = Matrix.lambdaMax A / Matrix.lambdaMin A := by
      rw [Matrix.posDefConditionNumber_eq_spectralExtrema, Matrix.lambdaMax_eq_sSup_spectrum,
        Matrix.lambdaMin_eq_sInf_spectrum]
    have hm_pos : 0 < Matrix.lambdaMin A := Matrix.lambdaMin_pos_of_posDef A hA
    have hratio_base :
        ρ =
          ((A.posDefConditionNumber hA) - 1) / ((A.posDefConditionNumber hA) + 1) := by
      rw [hκ_eq]
      have hM_pos := Matrix.lambdaMax_pos_of_posDef A hA
      dsimp [ρ]
      have hden : 0 < Matrix.lambdaMax A / Matrix.lambdaMin A + 1 :=
        add_pos (div_pos hM_pos hm_pos) zero_lt_one
      apply (eq_div_iff hden.ne').2
      field_simp [hm_pos.ne', (add_pos hM_pos hm_pos).ne']
    -- Combine exact-step optimality with the fixed-step contraction and rewrite the factor.
    calc
      (energyNorm A b hA (update (quadraticObjective A b c) αStar f)) ^ 2
          ≤ (energyNorm A b hA (update (quadraticObjective A b c) β f)) ^ 2 :=
            hsq_compare
      _ ≤ (ρ ^ 2) * (energyNorm A b hA f) ^ 2 := hsq_beta
      _ =
          ((((A.posDefConditionNumber hA) - 1) / ((A.posDefConditionNumber hA) + 1)) ^ 2) *
            (energyNorm A b hA f) ^ 2 := by
            rw [hratio_base]

/-- If a gradient step minimizes the profile against every positive step, its energy error
for a positive-definite affine quadratic is bounded by `(κ - 1) / (κ + 1)`
times the previous energy error, where `κ` is the matrix condition number. -/
theorem energyNorm_update_le_of_isMinOn
    (c : ℝ) (b : EuclideanSpace ℝ n) (A : Matrix n n ℝ) [Nonempty n] (hA : A.PosDef)
    (f : EuclideanSpace ℝ n) (α : ℝ)
    (hα : IsMinOn
      (LineSearch.profile
        (quadraticObjective A b c)
        f
        (direction (quadraticObjective A b c) f))
      (Set.Ioi (0 : ℝ))
      α) :
    energyNorm A b hA (update (quadraticObjective A b c) α f) ≤
      (((A.posDefConditionNumber hA) - 1) / ((A.posDefConditionNumber hA) + 1)) *
        energyNorm A b hA f := by
  let g : EuclideanSpace ℝ n := b + A.toEuclideanLin f
  let q : ℝ := ((A.posDefConditionNumber hA - 1) / ((A.posDefConditionNumber hA) + 1))
  by_cases hg : g = 0
  · -- When the gradient vanishes, the iterate is already the minimizer and the update is trivial.
    have hgrad_zero : gradient (quadraticObjective A b c) f = 0 := by
      rw [gradient_quadraticObjective A b c (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian),
        add_comm]
      exact hg
    have herrorImage_zero :
        A.toEuclideanLin (displacement A b f) = 0 := by
      rw [← gradient_eq_action_displacement c b A hA f]
      exact hgrad_zero
    have henergy_sq_zero : (energyNorm A b hA f) ^ 2 = 0 := by
      have hbridge := inverse_image_inner_eq_energyNorm_sq b A hA f
      simpa [herrorImage_zero] using hbridge.symm
    have henergy_zero : energyNorm A b hA f = 0 := sq_eq_zero_iff.mp henergy_sq_zero
    rw [update_eq_sub_smul_gradient, hgrad_zero]
    simp [henergy_zero]
  · -- In the nonzero branch, compare the exact line search with the explicit quadratic minimizer.
    let αStar : ℝ := ‖g‖ ^ 2 / inner ℝ (A.toEuclideanLin g) g
    have hden_pos : 0 < inner ℝ (A.toEuclideanLin g) g := hA.inner_toEuclideanLin_self_pos hg
    have hαStar_pos : 0 < αStar := by
      -- The explicit candidate step is positive because both numerator and denominator are.
      have hnum_pos : 0 < ‖g‖ ^ 2 := by
        have hnorm_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
        nlinarith
      exact div_pos hnum_pos hden_pos
    have hobjective_compare :
        quadraticObjective A b c (update (quadraticObjective A b c) α f) ≤
          quadraticObjective A b c (update (quadraticObjective A b c) αStar f) := by
      -- Evaluate the exact-line-search hypothesis directly at the positive candidate `αStar`.
      rw [isMinOn_iff] at hα
      have hprofile_compare := hα αStar hαStar_pos
      simpa [profile_apply_eq_update] using hprofile_compare
    have hgap_α :=
      objective_eq_min_add_half_energyNorm_sq c b A hA
        (update (quadraticObjective A b c) α f)
    have hgap_αStar :=
      objective_eq_min_add_half_energyNorm_sq c b A hA
        (update (quadraticObjective A b c) αStar f)
    have hsq_compare :
        (energyNorm A b hA (update (quadraticObjective A b c) α f)) ^ 2 ≤
          (energyNorm A b hA (update (quadraticObjective A b c) αStar f)) ^ 2 := by
      -- Subtract the common minimum objective value and clear the factor `1/2`.
      linarith [hobjective_compare, hgap_α, hgap_αStar]
    have hsq_candidate :
        (energyNorm A b hA (update (quadraticObjective A b c) αStar f)) ^ 2 ≤
          (q ^ 2) * (energyNorm A b hA f) ^ 2 := by
      -- Invoke the sharp squared contraction already proved for the explicit candidate step.
      simpa [g, q, αStar] using
        closedFormStep_energyNorm_sq_le c b A hA f
    have hq_nonneg : 0 ≤ q := (A.posDefConditionRatio_nonneg_lt_one hA).1
    have hsq_target :
        (energyNorm A b hA (update (quadraticObjective A b c) α f)) ^ 2 ≤
          (q * energyNorm A b hA f) ^ 2 := by
      -- Combine the squared comparison with the candidate-step contraction, then regroup.
      calc
        (energyNorm A b hA (update (quadraticObjective A b c) α f)) ^ 2
            ≤ (q ^ 2) * (energyNorm A b hA f) ^ 2 :=
              le_trans hsq_compare hsq_candidate
        _ = (q * energyNorm A b hA f) ^ 2 := by ring
    have hleft_nonneg :
        0 ≤ energyNorm A b hA (update (quadraticObjective A b c) α f) :=
      by
        rw [energyNorm_eq, Matrix.energyNorm_eq_sqrt_energyInner]
        exact Real.sqrt_nonneg _
    have hright_nonneg : 0 ≤ q * energyNorm A b hA f :=
      by
        rw [energyNorm_eq, Matrix.energyNorm_eq_sqrt_energyInner]
        exact mul_nonneg hq_nonneg (Real.sqrt_nonneg _)
    -- Unsquare the comparison once, using nonnegativity of both energy norms.
    exact (sq_le_sq₀ hleft_nonneg hright_nonneg).mp hsq_target

/-- With a positive exact line-search schedule for a positive-definite affine quadratic,
the energy error at iteration `v` is at most `((κ - 1) / (κ + 1)) ^ v` times
the initial energy error, where `κ` is the matrix condition number. -/
theorem energyNorm_iterates_le
    (c : ℝ) (b : EuclideanSpace ℝ n) (A : Matrix n n ℝ) [Nonempty n] (hA : A.PosDef)
    (τ : ℕ → ℝ) (f0 : EuclideanSpace ℝ n)
    (hτ : IsPositiveExactLineSearch (quadraticObjective A b c) τ f0)
    (v : ℕ) :
    energyNorm A b hA (gradient_method (quadraticObjective A b c) τ f0 v) ≤
      (((A.posDefConditionNumber hA) - 1) / ((A.posDefConditionNumber hA) + 1)) ^ v *
        energyNorm A b hA f0 := by
  let q : ℝ := ((A.posDefConditionNumber hA - 1) / (A.posDefConditionNumber hA + 1))
  have hq_nonneg : 0 ≤ q := (A.posDefConditionRatio_nonneg_lt_one hA).1
  have hτ_exact :
      ∀ v,
        LineSearch.IsExactStep
          (quadraticObjective A b c)
          (gradient_method (quadraticObjective A b c) τ f0 v)
          (direction (quadraticObjective A b c) (gradient_method (quadraticObjective A b c) τ f0 v))
          (τ v) :=
    (isPositiveExactLineSearch_iff (quadraticObjective A b c) τ f0).mp hτ
  have hτ_min :
      ∀ v,
        IsMinOn
          (LineSearch.profile
            (quadraticObjective A b c)
            (gradient_method (quadraticObjective A b c) τ f0 v)
            (direction (quadraticObjective A b c) (gradient_method (quadraticObjective A b c) τ f0 v)))
          (Set.Ioi (0 : ℝ))
          (τ v) :=
    fun v ↦ (hτ_exact v).isMinOn
  -- Iterate the one-step contraction produced by exact line search.
  induction v with
  | zero =>
      simp [gradient_method_zero]
  | succ v hv =>
      have hstep :=
        energyNorm_update_le_of_isMinOn c b A hA
          (gradient_method (quadraticObjective A b c) τ f0 v)
          (τ v)
          (hτ_min v)
      calc
        energyNorm A b hA (gradient_method (quadraticObjective A b c) τ f0 (v + 1))
            = energyNorm A b hA
                (update (quadraticObjective A b c) (τ v)
                  (gradient_method (quadraticObjective A b c) τ f0 v)) := by
                rw [gradient_method_succ_eq_update]
        _ ≤ q * energyNorm A b hA (gradient_method (quadraticObjective A b c) τ f0 v) := by
              simpa [q] using hstep
        _ ≤ q * (q ^ v * energyNorm A b hA f0) := by
              exact mul_le_mul_of_nonneg_left hv hq_nonneg
        _ = q ^ (v + 1) * energyNorm A b hA f0 := by
              simp [pow_succ, mul_assoc, mul_comm]

private theorem tendsto_quadraticMinimizer_of_nonempty [Nonempty n]
    (c : ℝ) (b : EuclideanSpace ℝ n) (A : Matrix n n ℝ) (hA : A.PosDef)
    (τ : ℕ → ℝ) (f0 : EuclideanSpace ℝ n)
    (hτ : IsPositiveExactLineSearch (quadraticObjective A b c) τ f0) :
    Filter.Tendsto (gradient_method (quadraticObjective A b c) τ f0) Filter.atTop
      (nhds (A.quadraticMinimizer b)) := by
  let q : ℝ := ((A.posDefConditionNumber hA - 1) / (A.posDefConditionNumber hA + 1))
  let C : ℝ := (Real.sqrt (sInf (spectrum ℝ A)))⁻¹
  have hq_nonneg : 0 ≤ q := (A.posDefConditionRatio_nonneg_lt_one hA).1
  have hq_lt_one : q < 1 := (A.posDefConditionRatio_nonneg_lt_one hA).2
  have hC_nonneg : 0 ≤ C := by
    simp [C]
  have hpow_tendsto :
      Filter.Tendsto (fun v : ℕ ↦ q ^ v * energyNorm A b hA f0)
        Filter.atTop (nhds 0) := by
    -- The geometric factor tends to zero because the contraction ratio lies in `[0, 1)`.
    simpa [q] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt_one).mul_const
        (energyNorm A b hA f0)
  have hbound_tendsto :
      Filter.Tendsto
        (fun v : ℕ ↦ C * (q ^ v * energyNorm A b hA f0))
        Filter.atTop
        (nhds 0) := by
    simpa [C] using (tendsto_const_nhds.mul hpow_tendsto)
  have herror_norm_tendsto :
      Filter.Tendsto
        (fun v : ℕ ↦ ‖displacement A b
          (gradient_method (quadraticObjective A b c) τ f0 v)‖)
        Filter.atTop
        (nhds 0) := by
    refine squeeze_zero (fun v ↦ norm_nonneg _) ?_ hbound_tendsto
    intro v
    calc
      ‖displacement A b (gradient_method (quadraticObjective A b c) τ f0 v)‖
          ≤ C * energyNorm A b hA (gradient_method (quadraticObjective A b c) τ f0 v) := by
            simpa [C] using
              norm_displacement_le_inv_sqrt_mul_energyNorm b A hA
                (gradient_method (quadraticObjective A b c) τ f0 v)
      _ ≤ C * (q ^ v * energyNorm A b hA f0) := by
            exact mul_le_mul_of_nonneg_left
              (energyNorm_iterates_le c b A hA τ f0 hτ v)
              hC_nonneg
  -- Convert the norm convergence of the error sequence into convergence to the minimizer.
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [displacement_eq_sub] using herror_norm_tendsto

/-- Gradient descent with positive exact line search for a positive-definite affine
quadratic converges in Euclidean norm to its inverse-form minimizer. -/
theorem tendsto_quadraticMinimizer
    (c : ℝ) (b : EuclideanSpace ℝ n) (A : Matrix n n ℝ) (hA : A.PosDef)
    (τ : ℕ → ℝ) (f0 : EuclideanSpace ℝ n)
    (hτ : IsPositiveExactLineSearch (quadraticObjective A b c) τ f0) :
    Filter.Tendsto (gradient_method (quadraticObjective A b c) τ f0) Filter.atTop
      (nhds (A.quadraticMinimizer b)) := by
  obtain hempty | hnonempty := isEmpty_or_nonempty n
  · have hconst :
        gradient_method (quadraticObjective A b c) τ f0 =
          fun _ : ℕ ↦ A.quadraticMinimizer b := by
      funext v
      apply PiLp.ext
      intro i
      exact (hempty.false i).elim
    rw [hconst]
    exact tendsto_const_nhds
  · exact @tendsto_quadraticMinimizer_of_nonempty n _ _ hnonempty c b A hA τ f0 hτ

end GradientDescent.Quadratic

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Normed.AveragedMap
public import ReasLib.Analysis.InnerProductSpace.FirmlyNonexpansive
public import ReasLib.Analysis.Normed.Nonexpansive
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.List.TFAE
import ReasLib.Analysis.InnerProductSpace.NormSquare
import ReasLib.Analysis.InnerProductSpace.Quadratic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TFAE

/-!
# Averaged maps in real inner product spaces

A map on a subset is averaged with parameter `α ∈ (0, 1)` exactly when it satisfies
a pairwise squared-norm inequality with a penalty on differences of the residual
`Id - T`. An equivalent formulation bounds the inner product of the input and
output differences. For `α ≤ 1 / 2`, averaged maps are firmly nonexpansive and monotone.

The composition of two averaged self-maps of the subset is averaged with parameter
`(α₁ + α₂ - 2 * α₁ * α₂) / (1 - α₁ * α₂)`. An averaged map also strictly
decreases the distance from each nonfixed point to any fixed point in its domain.
-/

public section

universe u

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
-/

section

variable {H : Type u} [NormedAddCommGroup H]
variable {D : Set H}

/-- On a subtype domain, `LipschitzWith 1` is equivalent to the
pairwise nonexpansive norm inequality. -/
-- Proof sketch: rewrite the metric Lipschitz estimate using `Subtype.dist_eq` and `dist_eq_norm`.
private lemma lipschitzWith_one_iff_pairwise_norm_sub_le {T : D → H} :
    LipschitzWith 1 T ↔ ∀ x y : D, ‖T x - T y‖ ≤ ‖(x : H) - y‖ := by
  constructor
  · intro hT x y
    -- Convert the ambient metric bound into the norm estimate on `H`.
    simpa [Subtype.dist_eq, dist_eq_norm] using hT.dist_le_mul x y
  · intro hT
    -- Repackage the pointwise norm control as a Lipschitz estimate.
    refine LipschitzWith.of_dist_le_mul ?_
    intro x y
    simpa only [NNReal.coe_one, one_mul, Subtype.dist_eq, dist_eq_norm] using hT x y

/-- Comparing the squared norms of two vectors is equivalent to
comparing their norms. -/
private lemma norm_sq_le_norm_sq_iff {x y : H} : ‖x‖ ^ 2 ≤ ‖y‖ ^ 2 ↔ ‖x‖ ≤ ‖y‖ :=
  sq_le_sq₀ (norm_nonneg x) (norm_nonneg y)

/-- The residual difference `((Id - T) x) - ((Id - T) y)` is
`(x - y) - (T x - T y)`. -/
-- Proof sketch: expand both subtractions and reassociate the resulting sum.
private lemma residual_difference_eq {T : D → H} (x y : D) :
    ((x : H) - T x) - (y - T y) = ((x : H) - y) - (T x - T y) := by
  -- This is the canonical regrouping of the residual terms.
  simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]

end

section

variable {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {D : Set H}

/-- Subtracting the affine transform at two points produces the
expected affine combination of the input and output differences. -/
-- Proof sketch: expand the subtraction and regroup the two scalar multiples separately.
private lemma averaging_transform_sub {α : ℝ} {T : D → H} (x y : D) :
    ((1 - 1 / α) • (x : H) + (1 / α) • T x) -
        ((1 - 1 / α) • (y : H) + (1 / α) • T y) =
      (1 - α⁻¹) • ((x : H) - y) + α⁻¹ • (T x - T y) := by
  -- Both sides are the same affine difference after distributing subtraction over addition.
  simp only [one_div, smul_sub]
  abel

end

section

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {D : Set H}

/-- For `α ∈ (0, 1)`, the inverse affine companion is nonexpansive exactly when the
pairwise squared-norm residual inequality holds. -/
-- Square the nonexpansive bound, rewrite the norm gap, and cancel the positive factor `α`.
private theorem averaging_transform_lipschitz_iff_residual_ineq
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {T : D → H} :
    LipschitzWith 1 (fun x : D ↦ (1 - 1 / α) • (x : H) + (1 / α) • T x) ↔
      ∀ x y : D,
        ‖T x - T y‖ ^ 2 ≤
          ‖(x : H) - y‖ ^ 2 -
            ((1 - α) / α) * ‖((x : H) - T x) - (y - T y)‖ ^ 2 := by
  rw [lipschitzWith_one_iff_pairwise_norm_sub_le]
  constructor
  · intro hS x y
    -- First square the nonexpansive estimate for the affine transform.
    have hSxy := hS x y
    rw [averaging_transform_sub] at hSxy
    have hsq :
        ‖(1 - α⁻¹) • ((x : H) - y) + α⁻¹ • (T x - T y)‖ ^ 2 ≤ ‖(x : H) - y‖ ^ 2 := by
      exact (norm_sq_le_norm_sq_iff).2 hSxy
    have hnonneg :
        0 ≤ α ^ 2 *
          (‖(x : H) - y‖ ^ 2 -
            ‖(1 - α⁻¹) • ((x : H) - y) + α⁻¹ • (T x - T y)‖ ^ 2) := by
      -- Multiplying by the positive factor `α^2` preserves nonnegativity.
      exact mul_nonneg (sq_nonneg α) (sub_nonneg.mpr hsq)
    have hrewrite :
        0 ≤ α *
          (‖(x : H) - y‖ ^ 2 -
            α⁻¹ * (1 - α) * ‖((x : H) - y) - (T x - T y)‖ ^ 2 -
              ‖T x - T y‖ ^ 2) := by
      -- The quadratic identity rewrites the scaled squared-norm gap into the residual expression.
      rwa [InnerProductSpace.sq_mul_norm_sq_sub_norm_sq_inv_affine_eq_norm_sub
        ((x : H) - y) (T x - T y) hα] at hnonneg
    have hgap :
        0 ≤ ‖(x : H) - y‖ ^ 2 -
          α⁻¹ * (1 - α) * ‖((x : H) - y) - (T x - T y)‖ ^ 2 -
            ‖T x - T y‖ ^ 2 := by
      -- Divide by the positive scalar `α`.
      exact nonneg_of_mul_nonneg_right hrewrite hα.1
    have htarget :
        ‖T x - T y‖ ^ 2 ≤
          ‖(x : H) - y‖ ^ 2 -
            α⁻¹ * (1 - α) * ‖((x : H) - y) - (T x - T y)‖ ^ 2 := by
      -- Rearranging isolates the `‖T x - T y‖^2` term.
      exact sub_nonneg.mp hgap
    -- Rewrite the residual difference into the `(Id - T)` form.
    simpa [div_eq_mul_inv, mul_comm, residual_difference_eq] using htarget
  · intro hS x y
    -- Start from the residual inequality and rewrite it in the `d - t` form from the quadratic identity.
    have htarget :
        ‖T x - T y‖ ^ 2 ≤
          ‖(x : H) - y‖ ^ 2 -
            α⁻¹ * (1 - α) * ‖((x : H) - y) - (T x - T y)‖ ^ 2 := by
      simpa [div_eq_mul_inv, mul_comm, residual_difference_eq] using hS x y
    have hgap :
        0 ≤ ‖(x : H) - y‖ ^ 2 -
          α⁻¹ * (1 - α) * ‖((x : H) - y) - (T x - T y)‖ ^ 2 -
            ‖T x - T y‖ ^ 2 := by
      -- Move the right-hand side of the residual inequality to the left.
      exact sub_nonneg.mpr htarget
    have hnonneg :
        0 ≤ α *
          (‖(x : H) - y‖ ^ 2 -
            α⁻¹ * (1 - α) * ‖((x : H) - y) - (T x - T y)‖ ^ 2 -
              ‖T x - T y‖ ^ 2) := by
      -- Multiply by the positive scalar `α`.
      exact mul_nonneg (le_of_lt hα.1) hgap
    have hrewrite :
        0 ≤ α ^ 2 *
          (‖(x : H) - y‖ ^ 2 -
            ‖(1 - α⁻¹) • ((x : H) - y) + α⁻¹ • (T x - T y)‖ ^ 2) := by
      -- The quadratic identity identifies the same quadratic quantity.
      rw [InnerProductSpace.sq_mul_norm_sq_sub_norm_sq_inv_affine_eq_norm_sub
        ((x : H) - y) (T x - T y) hα]
      exact hnonneg
    have hsq :
        ‖(1 - α⁻¹) • ((x : H) - y) + α⁻¹ • (T x - T y)‖ ^ 2 ≤ ‖(x : H) - y‖ ^ 2 := by
      -- Remove the positive factor `α^2`.
      have hgap' :
          0 ≤ ‖(x : H) - y‖ ^ 2 -
            ‖(1 - α⁻¹) • ((x : H) - y) + α⁻¹ • (T x - T y)‖ ^ 2 := by
        have hαsq : 0 < α ^ 2 := pow_pos hα.1 _
        exact nonneg_of_mul_nonneg_right hrewrite hαsq
      exact sub_nonneg.mp hgap'
    -- Finally unsquare the estimate to recover the Lipschitz bound.
    have hsq' :
        ‖((1 - 1 / α) • (x : H) + (1 / α) • T x) -
            ((1 - 1 / α) • (y : H) + (1 / α) • T y)‖ ^ 2 ≤
          ‖(x : H) - y‖ ^ 2 := by
      rw [averaging_transform_sub]
      exact hsq
    exact (norm_sq_le_norm_sq_iff).1 hsq'

/-- For `α ∈ (0, 1)`, the inverse affine companion is nonexpansive exactly when
the pairwise inner-product bound holds. -/
-- Square the nonexpansive bound and rewrite the resulting norm gap in terms of the inner product.
private theorem averaging_transform_lipschitz_iff_inner_ineq
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {T : D → H} :
    LipschitzWith 1 (fun x : D ↦ (1 - 1 / α) • (x : H) + (1 / α) • T x) ↔
      ∀ x y : D,
        ‖T x - T y‖ ^ 2 + (1 - 2 * α) * ‖(x : H) - y‖ ^ 2 ≤
          2 * (1 - α) * inner ℝ ((x : H) - y) (T x - T y) := by
  rw [lipschitzWith_one_iff_pairwise_norm_sub_le]
  constructor
  · intro hS x y
    -- Square the pairwise nonexpansive estimate for the affine transform.
    have hSxy := hS x y
    rw [averaging_transform_sub] at hSxy
    have hsq :
        ‖(1 - α⁻¹) • ((x : H) - y) + α⁻¹ • (T x - T y)‖ ^ 2 ≤ ‖(x : H) - y‖ ^ 2 := by
      exact (norm_sq_le_norm_sq_iff).2 hSxy
    have hnonneg :
        0 ≤ α ^ 2 *
          (‖(x : H) - y‖ ^ 2 -
            ‖(1 - α⁻¹) • ((x : H) - y) + α⁻¹ • (T x - T y)‖ ^ 2) := by
      -- Multiplying by `α^2 > 0` preserves the squared comparison.
      exact mul_nonneg (sq_nonneg α) (sub_nonneg.mpr hsq)
    have hrewrite :
        0 ≤
          2 * (1 - α) * inner ℝ ((x : H) - y) (T x - T y) -
            (‖T x - T y‖ ^ 2 + (1 - 2 * α) * ‖(x : H) - y‖ ^ 2) := by
      -- The quadratic identity rewrites the scaled gap into the inner-product expression.
      rw [← InnerProductSpace.sq_mul_norm_sq_sub_norm_sq_inv_affine_eq_inner_sub
        ((x : H) - y) (T x - T y) hα]
      exact hnonneg
    -- Rearranging gives the inner-product bound.
    exact sub_nonneg.mp hrewrite
  · intro hS x y
    have hrewrite :
        0 ≤
          2 * (1 - α) * inner ℝ ((x : H) - y) (T x - T y) -
            (‖T x - T y‖ ^ 2 + (1 - 2 * α) * ‖(x : H) - y‖ ^ 2) := by
      -- Move the inner-product bound into the corresponding nonnegative gap.
      exact sub_nonneg.mpr (hS x y)
    have hnonneg :
        0 ≤ α ^ 2 *
          (‖(x : H) - y‖ ^ 2 -
            ‖(1 - α⁻¹) • ((x : H) - y) + α⁻¹ • (T x - T y)‖ ^ 2) := by
      -- Rewrite the quadratic quantity back into the scaled norm gap.
      rw [InnerProductSpace.sq_mul_norm_sq_sub_norm_sq_inv_affine_eq_inner_sub
        ((x : H) - y) (T x - T y) hα]
      exact hrewrite
    have hsq :
        ‖(1 - α⁻¹) • ((x : H) - y) + α⁻¹ • (T x - T y)‖ ^ 2 ≤ ‖(x : H) - y‖ ^ 2 := by
      -- The positivity of `α^2` lets us remove the scalar factor.
      have hgap :
          0 ≤ ‖(x : H) - y‖ ^ 2 -
            ‖(1 - α⁻¹) • ((x : H) - y) + α⁻¹ • (T x - T y)‖ ^ 2 := by
        have hαsq : 0 < α ^ 2 := pow_pos hα.1 _
        exact nonneg_of_mul_nonneg_right hnonneg hαsq
      exact sub_nonneg.mp hgap
    -- Unsquare the estimate to recover nonexpansiveness.
    have hsq' :
        ‖((1 - 1 / α) • (x : H) + (1 / α) • T x) -
            ((1 - 1 / α) • (y : H) + (1 / α) • T y)‖ ^ 2 ≤
          ‖(x : H) - y‖ ^ 2 := by
      rw [averaging_transform_sub]
      exact hsq
    exact (norm_sq_le_norm_sq_iff).1 hsq'

/-- For `α ∈ (0, 1)`, a map is `α`-averaged exactly when the squared distance between
its values is bounded by the squared input distance minus `(1 - α) / α` times the
squared distance between the residuals `x - T x` and `y - T y`. -/
theorem averagedWith_iff_residual_sqnorm_ineq
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {T : D → H} :
    AveragedWith α T ↔
      ∀ x y : D,
        ‖T x - T y‖ ^ 2 ≤
          ‖(x : H) - y‖ ^ 2 -
            ((1 - α) / α) * ‖((x : H) - T x) - (y - T y)‖ ^ 2 := by
  rw [averagedWith_iff_lipschitz_transform hα, averaging_transform_lipschitz_iff_residual_ineq hα]

/-- An `α`-averaged map `T : D → H` on a subset of a real inner product space is firmly
nonexpansive on `D` if `α ≤ 1 / 2`. -/
theorem AveragedWith.firmlyNonexpansiveOn_of_le_half {α : ℝ} {T : D → H}
    (hT : AveragedWith α T) (hα : α ≤ 1 / 2) :
    SubtypeFirmness.FirmlyNonexpansiveOn D T := by
  rw [SubtypeFirmness.firmlyNonexpansiveOn_iff]
  have hαIoo := hT.mem_Ioo
  have hcoeff : 1 ≤ (1 - α) / α :=
    (le_div_iff₀ hαIoo.1).2 (by linarith only [hα])
  intro x y
  have hresidual := (averagedWith_iff_residual_sqnorm_ineq hαIoo).mp hT x y
  have hscaled :
      ‖((x : H) - T x) - (y - T y)‖ ^ 2 ≤
        ((1 - α) / α) * ‖((x : H) - T x) - (y - T y)‖ ^ 2 := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ‖((x : H) - T x) - (y - T y)‖)
  have hbound := hresidual.trans (sub_le_sub_left hscaled (‖(x : H) - y‖ ^ 2))
  rw [residual_difference_eq, norm_sub_sq_real ((x : H) - y) (T x - T y)] at hbound
  linarith only [hbound]

open scoped InnerProductSpace in
/-- An `α`-averaged map on a subset of a real inner product space is monotone if
`α ≤ 1 / 2`: the inner product of the input and output differences is nonnegative. -/
theorem AveragedWith.monotone_of_le_half {α : ℝ} {T : D → H}
    (hT : AveragedWith α T) (hα : α ≤ (1 / 2 : ℝ)) (x y : D) :
    0 ≤ ⟪(x : H) - y, T x - T y⟫_ℝ := by
  exact SubtypeFirmness.FirmlyNonexpansiveOn.monotone
    (AveragedWith.firmlyNonexpansiveOn_of_le_half hT hα) x y

/-- For `α ∈ (0, 1)`, a map is `α`-averaged exactly when, for every pair of inputs,
twice `1 - α` times the inner product of the input and output differences bounds the
squared output distance plus `1 - 2 * α` times the squared input distance. -/
theorem averagedWith_iff_inner_ineq
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {T : D → H} :
    AveragedWith α T ↔
      ∀ x y : D,
        ‖T x - T y‖ ^ 2 + (1 - 2 * α) * ‖(x : H) - y‖ ^ 2 ≤
          2 * (1 - α) * inner ℝ ((x : H) - y) (T x - T y) := by
  rw [averagedWith_iff_lipschitz_transform hα, averaging_transform_lipschitz_iff_inner_ineq hα]

/-- For `α ∈ (0, 1)`, averagedness of a map on a subset of a real inner product space
is equivalent to nonexpansiveness of its inverse affine companion, the squared-norm
residual inequality, and the pairwise inner-product bound. -/
-- Proof sketch: prove `(1) ↔ (2)` by solving the affine identity for the companion map,
-- prove `(2) ↔ (3)` by expanding the norm of
-- `((1 - 1 / α) • (x - y) + (1 / α) • (T x - T y))`, and obtain `(3) ↔ (4)` by expanding
-- `‖((x - T x) - (y - T y))‖ ^ 2`.
theorem averagedWith_tfae (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (T : D → H) :
    [ AveragedWith α T,
      LipschitzWith 1 (fun x : D ↦ (1 - 1 / α) • (x : H) + (1 / α) • T x),
      ∀ x y : D,
        ‖T x - T y‖ ^ 2 ≤
          ‖(x : H) - y‖ ^ 2 -
            ((1 - α) / α) * ‖((x : H) - T x) - (y - T y)‖ ^ 2,
      ∀ x y : D,
        ‖T x - T y‖ ^ 2 + (1 - 2 * α) * ‖(x : H) - y‖ ^ 2 ≤
          2 * (1 - α) * inner ℝ ((x : H) - y) (T x - T y) ].TFAE := by
  tfae_have 1 ↔ 2 := by
    exact averagedWith_iff_lipschitz_transform hα
  tfae_have 1 ↔ 3 := by
    exact averagedWith_iff_residual_sqnorm_ineq hα
  tfae_have 1 ↔ 4 := by
    exact averagedWith_iff_inner_ineq hα
  tfae_finish

end

/-- The averaging constant attached to the composition of an `α₁`-averaged map with an
`α₂`-averaged map. -/
@[expose] noncomputable def compositionAveragingConstant (α₁ α₂ : ℝ) : ℝ :=
  (α₁ + α₂ - 2 * α₁ * α₂) / (1 - α₁ * α₂)

/-- The composition averaging constant attached to two parameters in `(0, 1)` also lies in
`(0, 1)`. -/
theorem compositionAveragingConstant_mem_Ioo
    {α₁ α₂ : ℝ} (hα₁ : α₁ ∈ Set.Ioo (0 : ℝ) 1) (hα₂ : α₂ ∈ Set.Ioo (0 : ℝ) 1) :
    compositionAveragingConstant α₁ α₂ ∈ Set.Ioo (0 : ℝ) 1 := by
  have h₁ : 0 < 1 - α₁ := sub_pos.mpr hα₁.2
  have h₂ : 0 < 1 - α₂ := sub_pos.mpr hα₂.2
  have hnum_pos : 0 < α₁ + α₂ - 2 * α₁ * α₂ := by
    have h := add_pos (mul_pos hα₁.1 h₂) (mul_pos hα₂.1 h₁)
    nlinarith only [h]
  have hnum_lt_denom : α₁ + α₂ - 2 * α₁ * α₂ < 1 - α₁ * α₂ := by
    nlinarith only [mul_pos h₁ h₂]
  have hdenom_pos := hnum_pos.trans hnum_lt_denom
  exact ⟨div_pos hnum_pos hdenom_pos, (div_lt_one hdenom_pos).2 hnum_lt_denom⟩

section

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {D : Set H}

/-- The affine combination of two squared norms bounds the squared distance multiplied
by the product of the two weights, for any real weight and its complement. -/
private lemma weighted_sqnorm_ge_mul_norm_sub_sq (u v : H) (lam : ℝ) :
    lam * ‖u‖ ^ 2 + (1 - lam) * ‖v‖ ^ 2 ≥ lam * (1 - lam) * ‖u - v‖ ^ 2 := by
  have hidentity := InnerProductSpace.norm_sq_affine_combination u v lam
  have hnonneg : 0 ≤ ‖lam • u + (1 - lam) • v‖ ^ 2 := sq_nonneg _
  nlinarith [hidentity, hnonneg]

omit [InnerProductSpace ℝ H] in
/-- Subtracting the reversed residual difference of `T₂` from the residual difference
of `T₁` at `T₂ x` and `T₂ y` gives the residual difference of `T₁ ∘ T₂`. -/
private lemma composition_residual_eq_defect_sub_reverse_defect
    (T₁ T₂ : D → D) (x y : D) :
    (((T₂ x : H) - T₁ (T₂ x)) - ((T₂ y : H) - T₁ (T₂ y))) -
        (((y : H) - T₂ y) - ((x : H) - T₂ x)) =
      ((x : H) - T₁ (T₂ x)) - (y - T₁ (T₂ y)) := by
  abel

/-- If `T₁` and `T₂` are respectively `α₁`- and `α₂`-averaged self-maps of a subset of
a real inner product space, then `T₁ ∘ T₂` is averaged with parameter
`compositionAveragingConstant α₁ α₂`. -/
theorem averagedWith_comp {α₁ α₂ : ℝ} {T₁ T₂ : D → D}
    (hT₁ : AveragedWith α₁ (fun x : D ↦ (T₁ x : H)))
    (hT₂ : AveragedWith α₂ (fun x : D ↦ (T₂ x : H))) :
    AveragedWith (compositionAveragingConstant α₁ α₂) (fun x : D ↦ (T₁ (T₂ x) : H)) := by
  let α : ℝ := compositionAveragingConstant α₁ α₂
  let A : ℝ := (1 - α₁) / α₁
  let B : ℝ := (1 - α₂) / α₂
  let τ : ℝ := A + B
  have hα₁ : α₁ ∈ Set.Ioo (0 : ℝ) 1 := hT₁.mem_Ioo
  have hα₂ : α₂ ∈ Set.Ioo (0 : ℝ) 1 := hT₂.mem_Ioo
  have hα : α ∈ Set.Ioo (0 : ℝ) 1 := compositionAveragingConstant_mem_Ioo hα₁ hα₂
  have hA_pos : 0 < A := by
    dsimp [A]
    exact div_pos (sub_pos.mpr hα₁.2) hα₁.1
  have hB_pos : 0 < B := by
    dsimp [B]
    exact div_pos (sub_pos.mpr hα₂.2) hα₂.1
  have hτ_pos : 0 < τ := by
    dsimp [τ]
    linarith
  rw [averagedWith_iff_residual_sqnorm_ineq hα]
  intro x y
  let a : H := ((T₂ x : H) - T₁ (T₂ x)) - ((T₂ y : H) - T₁ (T₂ y))
  let b : H := ((y : H) - T₂ y) - ((x : H) - T₂ x)
  have hT₁ineq := (averagedWith_iff_residual_sqnorm_ineq hα₁).1 hT₁ (T₂ x) (T₂ y)
  have hT₁ineq' :
      ‖(T₁ (T₂ x) : H) - T₁ (T₂ y)‖ ^ 2 ≤ ‖(T₂ x : H) - T₂ y‖ ^ 2 - A * ‖a‖ ^ 2 := by
    simpa [A, a] using hT₁ineq
  have hT₂ineq := (averagedWith_iff_residual_sqnorm_ineq hα₂).1 hT₂ x y
  have hT₂ineq' :
      ‖(T₂ x : H) - T₂ y‖ ^ 2 ≤ ‖(x : H) - y‖ ^ 2 - B * ‖b‖ ^ 2 := by
    have hb_eq :
        b = - (((x : H) - T₂ x) - (y - T₂ y)) := by
      simp [b, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
    calc
      ‖(T₂ x : H) - T₂ y‖ ^ 2
          ≤ ‖(x : H) - y‖ ^ 2 - B * ‖((x : H) - T₂ x) - (y - T₂ y)‖ ^ 2 := by
            simpa [B] using hT₂ineq
      _ = ‖(x : H) - y‖ ^ 2 - B * ‖b‖ ^ 2 := by
            rw [hb_eq, norm_neg]
  have hsum :
      ‖(T₁ (T₂ x) : H) - T₁ (T₂ y)‖ ^ 2 ≤
        ‖(x : H) - y‖ ^ 2 - A * ‖a‖ ^ 2 - B * ‖b‖ ^ 2 := by
    nlinarith [hT₁ineq', hT₂ineq']
  have hweighted :
      (A / τ) * (1 - A / τ) * ‖a - b‖ ^ 2 ≤
        (A / τ) * ‖a‖ ^ 2 + (1 - A / τ) * ‖b‖ ^ 2 := by
    simpa using weighted_sqnorm_ge_mul_norm_sub_sq a b (A / τ)
  have hτ_ne : τ ≠ 0 := ne_of_gt hτ_pos
  have hone_sub : 1 - A / τ = B / τ := by
    field_simp [hτ_ne]
    change A + B - A = B
    ring
  have hweighted' :
      (A / τ) * (B / τ) * ‖a - b‖ ^ 2 ≤
        (A / τ) * ‖a‖ ^ 2 + (B / τ) * ‖b‖ ^ 2 := by
    simpa [hone_sub] using hweighted
  have hmerge :
      (A * B / τ) * ‖a - b‖ ^ 2 ≤ A * ‖a‖ ^ 2 + B * ‖b‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hweighted' (le_of_lt hτ_pos)
    have hleft :
        τ * ((A / τ) * (B / τ) * ‖a - b‖ ^ 2) = (A * B / τ) * ‖a - b‖ ^ 2 := by
      field_simp [hτ_ne]
    have hright :
        τ * ((A / τ) * ‖a‖ ^ 2 + (B / τ) * ‖b‖ ^ 2) = A * ‖a‖ ^ 2 + B * ‖b‖ ^ 2 := by
      field_simp [hτ_ne]
    rw [hleft, hright] at hmul
    exact hmul
  have hresidual :
      a - b = ((x : H) - T₁ (T₂ x)) - (y - T₁ (T₂ y)) := by
    simpa [a, b] using composition_residual_eq_defect_sub_reverse_defect T₁ T₂ x y
  have hcoeff :
      A * B / τ = (1 - α) / α := by
    have hα₁_ne : α₁ ≠ 0 := ne_of_gt hα₁.1
    have hα₂_ne : α₂ ≠ 0 := ne_of_gt hα₂.1
    have hprod : α₁ * α₂ < 1 := calc
      α₁ * α₂ < α₁ * 1 := mul_lt_mul_of_pos_left hα₂.2 hα₁.1
      _ = α₁ := mul_one _
      _ < 1 := hα₁.2
    have hdenom_ne : 1 - α₁ * α₂ ≠ 0 := ne_of_gt (sub_pos.mpr hprod)
    have hnum_ne : α₁ + α₂ - 2 * α₁ * α₂ ≠ 0 := by
      intro hz
      have hα_pos : 0 < α := hα.1
      simp [α, compositionAveragingConstant, hz] at hα_pos
    have hτ_eq : τ = (α₁ + α₂ - 2 * α₁ * α₂) / (α₁ * α₂) := by
      dsimp [τ, A, B]
      field_simp [hα₁_ne, hα₂_ne]
      ring
    rw [hτ_eq]
    dsimp [A, B, α, compositionAveragingConstant]
    field_simp [hα₁_ne, hα₂_ne, hdenom_ne, hnum_ne]
    ring
  have hresidual_control :
      ((1 - α) / α) * ‖((x : H) - T₁ (T₂ x)) - (y - T₁ (T₂ y))‖ ^ 2 ≤
        A * ‖a‖ ^ 2 + B * ‖b‖ ^ 2 := by
    calc
      ((1 - α) / α) * ‖((x : H) - T₁ (T₂ x)) - (y - T₁ (T₂ y))‖ ^ 2
          = (A * B / τ) * ‖a - b‖ ^ 2 := by
            rw [← hcoeff, ← hresidual]
      _ ≤ A * ‖a‖ ^ 2 + B * ‖b‖ ^ 2 := hmerge
  have htarget :
      ‖(T₁ (T₂ x) : H) - T₁ (T₂ y)‖ ^ 2 ≤
        ‖(x : H) - y‖ ^ 2 -
          ((1 - α) / α) * ‖((x : H) - T₁ (T₂ x)) - (y - T₁ (T₂ y))‖ ^ 2 := by
    nlinarith [hsum, hresidual_control]
  simpa [α] using htarget

end

section

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {D : Set H} {T : H → H} {α : ℝ}

/-- For a nonzero averaging parameter in `(0, 1)`, a fixed point of the affine average
is a fixed point of its companion map. -/
private lemma companion_fixed_of_isFixedPt
    (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {T R : D → H} (hT : ∀ x : D, T x = (1 - α) • (x : H) + α • R x)
    {p : D} (hp : T p = p) :
    R p = p := by
  have h_avg : (p : H) = (1 - α) • (p : H) + α • R p := by
    calc
      (p : H) = T p := hp.symm
      _ = (1 - α) • (p : H) + α • R p := hT p
  have hsmul : α • (p : H) = α • R p := by
    have hp_sub : (p : H) - (1 - α) • (p : H) = α • (p : H) := by
      module
    have hsub : (p : H) - (1 - α) • (p : H) = α • R p := by
      simpa using congrArg (fun z ↦ z - (1 - α) • (p : H)) h_avg
    calc
      α • (p : H) = (p : H) - (1 - α) • (p : H) := hp_sub.symm
      _ = α • R p := hsub
  have hα_ne : α ≠ 0 := ne_of_gt hα.1
  exact smul_right_injective H hα_ne hsmul.symm

/-- For an affine average with weight `α ∈ (0, 1)` and a nonexpansive companion `R`,
the squared distance of `T x` to a fixed point `p` plus
`α * (1 - α) * ‖x - R x‖ ^ 2` is bounded by the squared distance from `x` to `p`. -/
private lemma averaged_sqnorm_le_sqnorm_sub_correction
    (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {T R : D → H} (hR : LipschitzWith 1 R)
    (hT : ∀ x : D, T x = (1 - α) • (x : H) + α • R x)
    (x p : D) (hp : T p = p) :
    ‖T x - p‖ ^ 2 + α * (1 - α) * ‖(x : H) - R x‖ ^ 2 ≤ ‖(x : H) - p‖ ^ 2 := by
  have hRp : R p = p := companion_fixed_of_isFixedPt hα hT hp
  have hR_le : ‖R x - p‖ ≤ ‖(x : H) - p‖ := by
    simpa [Subtype.dist_eq, dist_eq_norm, hRp, one_mul] using hR.dist_le_mul x p
  have hR_sq_le : ‖R x - p‖ ^ 2 ≤ ‖(x : H) - p‖ ^ 2 := by
    exact pow_le_pow_left₀ (norm_nonneg _) hR_le 2
  have hTx_vec :
      T x - p = α • (R x - p) + (1 - α) • ((x : H) - p) := by
    rw [hT x]
    module
  have hTx_rewrite :
      ‖T x - p‖ ^ 2 = ‖α • (R x - p) + (1 - α) • ((x : H) - p)‖ ^ 2 := by
    simp [hTx_vec]
  have hdiff_rewrite :
      ‖(x : H) - R x‖ ^ 2 = ‖(R x - p) - ((x : H) - p)‖ ^ 2 := by
    congr 1
    rw [show (R x - p) - ((x : H) - p) = R x - x by abel]
    rw [norm_sub_rev]
  have h_affine :
      ‖T x - p‖ ^ 2 + α * (1 - α) * ‖(x : H) - R x‖ ^ 2 =
        α * ‖R x - p‖ ^ 2 + (1 - α) * ‖(x : H) - p‖ ^ 2 := by
    rw [hTx_rewrite, hdiff_rewrite]
    simpa using
      InnerProductSpace.norm_sq_affine_combination (R x - p) ((x : H) - p) α
  calc
    ‖T x - p‖ ^ 2 + α * (1 - α) * ‖(x : H) - R x‖ ^ 2
        = α * ‖R x - p‖ ^ 2 + (1 - α) * ‖(x : H) - p‖ ^ 2 := h_affine
    _ ≤ α * ‖(x : H) - p‖ ^ 2 + (1 - α) * ‖(x : H) - p‖ ^ 2 := by
      exact add_le_add (mul_le_mul_of_nonneg_left hR_sq_le hα.1.le) le_rfl
    _ = ‖(x : H) - p‖ ^ 2 := by ring

/-- If the affine average moves a point, its companion map also moves that point. -/
private lemma companion_ne_of_not_isFixedPt
    {T R : D → H} (hT : ∀ x : D, T x = (1 - α) • (x : H) + α • R x)
    {x : D} (hx : T x ≠ x) :
    (x : H) ≠ R x := by
  intro hRx
  have hTx : T x = x := by
    calc
      T x = (1 - α) • (x : H) + α • R x := hT x
      _ = (1 - α) • (x : H) + α • (x : H) := by rw [← hRx]
      _ = ((1 - α) + α) • (x : H) := by rw [← add_smul]
      _ = (1 : ℝ) • (x : H) := by congr 1; ring
      _ = x := one_smul ℝ (x : H)
  exact hx hTx

/-- If the restriction of `T` to `D` is `α`-averaged in a real inner product space,
then every nonfixed point of `D` moves strictly closer to each fixed point in `D`. -/
theorem averaged_strictlyQuasinonexpansiveOn
    (hT : AveragedWith α (fun x : D ↦ T x)) :
    StrictlyQuasinonexpansiveOn D T := by
  rcases averagedWith_iff.mp hT with ⟨hα, R, hR, hTR⟩
  have hrepr : ∀ x : D, T x = (1 - α) • (x : H) + α • R x := by
    intro x
    simpa using congrArg (fun f : D → H ↦ f x) hTR
  change IsStrictlyQuasinonexpansiveOn (fun x : D ↦ T x)
  rw [isStrictlyQuasinonexpansiveOn_iff]
  intro x p hp hx
  have hsq := averaged_sqnorm_le_sqnorm_sub_correction hα hR hrepr x p hp
  have hxR_ne : (x : H) ≠ R x := companion_ne_of_not_isFixedPt hrepr hx
  have hnorm_pos : 0 < ‖(x : H) - R x‖ := by
    rw [norm_pos_iff]
    exact sub_ne_zero.mpr hxR_ne
  have hcorr_pos : 0 < α * (1 - α) * ‖(x : H) - R x‖ ^ 2 := by
    have h_one_sub_pos : 0 < 1 - α := sub_pos.mpr hα.2
    have hnorm_sq_pos : 0 < ‖(x : H) - R x‖ ^ 2 := by nlinarith
    exact mul_pos (mul_pos hα.1 h_one_sub_pos) hnorm_sq_pos
  have hTx_sq_lt : ‖T x - p‖ ^ 2 < ‖(x : H) - p‖ ^ 2 := by
    nlinarith [hsq, hcorr_pos]
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hTx_sq_lt

/-- If the restriction of `T` to `D` is `α`-averaged in a real inner product space,
then applying `T` to any point of `D` cannot increase its distance to a fixed point in `D`. -/
theorem averaged_quasinonexpansiveOn
    (hT : AveragedWith α (fun x : D ↦ T x)) :
    QuasinonexpansiveOn D T :=
  (averaged_strictlyQuasinonexpansiveOn hT).quasinonexpansiveOn

end

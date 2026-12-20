/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InnerProductSpace.Hyperplane
public import ReasLib.Optimization.Proximal.Scalar.AbsoluteValue
public import ReasLib.Optimization.Proximal.Scalar.Cubic
public import ReasLib.Optimization.Proximal.Scalar.Linear
public import ReasLib.Optimization.Proximal.Scalar.LogBarrier
public import Mathlib.Data.EReal.Operations
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Proximal mapping of an absolute inner product

For a nonzero normal vector `a`, minimizing the proximal objective for
`u ↦ |⟪a, u⟫|` reduces to a scalar absolute-value proximal problem. At
a fixed value of the inner product, the closest point to the input lies
on the line through the input parallel to `a`. The resulting proximal
set is a singleton given by soft thresholding at threshold `‖a‖²` and
lifting the scalar correction along `a`.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 6.
-/

@[expose] public section

noncomputable section

universe u

open scoped RealInnerProductSpace

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The unit absolute-value penalty composed with the inner-product functional evaluates to
the absolute value of the inner product. -/
@[simp] theorem absolute_value_penalty_one_comp_innerSL_apply (a u : E) :
    (absolute_value_penalty 1 ∘ innerSL ℝ a) u = ((|⟪a, u⟫| : ℝ) : EReal) := by
  simp [absolute_value_penalty_apply]

/-- On the normalized rank-one section, the scalar absolute-value proximal objective
equals the absolute-inner-product proximal objective multiplied by the squared normal norm. -/
lemma proximal_objective_abs_inner_on_section (a x : E) (ha : a ≠ 0) (z : ℝ) :
    proximal_objective (absolute_value_penalty (‖a‖ ^ 2)) ⟪a, x⟫ z =
      (((‖a‖ ^ 2 : ℝ) : EReal) *
        proximal_objective (absolute_value_penalty 1 ∘ innerSL ℝ a) x
          (rank_one_section a x (‖a‖ ^ 2) z)) := by
  have hα : ‖a‖ ^ 2 ≠ 0 := by
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
  have hs_nonneg : 0 ≤ ((‖a‖ ^ 2 : ℝ) : EReal) := by
    exact_mod_cast sq_nonneg ‖a‖
  have hs_top : ((‖a‖ ^ 2 : ℝ) : EReal) ≠ ⊤ := EReal.coe_ne_top _
  have hquad :
      ((((1 / 2 : ℝ) * ‖z - ⟪a, x⟫‖ ^ (2 : ℕ)) : ℝ) : EReal) =
        (((‖a‖ ^ 2 : ℝ) : EReal) *
          (((((1 / 2 : ℝ) * ‖rank_one_section a x (‖a‖ ^ 2) z - x‖ ^ (2 : ℕ)) : ℝ)) :
            EReal)) := by
    -- The section displacement is exactly the scaled rank-one correction along `a`.
    exact_mod_cast (show ((1 / 2 : ℝ) * ‖z - ⟪a, x⟫‖ ^ (2 : ℕ)) =
      (‖a‖ ^ 2) * ((1 / 2 : ℝ) * ‖rank_one_section a x (‖a‖ ^ 2) z - x‖ ^ (2 : ℕ)) by
      rw [show rank_one_section a x (‖a‖ ^ 2) z - x = (((z - ⟪a, x⟫) / (‖a‖ ^ 2)) • a) by
            simp [rank_one_section]]
      rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs]
      rw [pow_two, mul_pow, sq_abs, pow_two]
      field_simp [hα])
  have hsection :
      absolute_value_penalty 1 z +
          (((((1 / 2 : ℝ) * ‖rank_one_section a x (‖a‖ ^ 2) z - x‖ ^ (2 : ℕ)) : ℝ)) : EReal) =
        proximal_objective (absolute_value_penalty 1 ∘ innerSL ℝ a) x
          (rank_one_section a x (‖a‖ ^ 2) z) := by
    -- On the section, the penalty term becomes `|z|`.
    rw [proximal_objective_apply, absolute_value_penalty_one_comp_innerSL_apply,
      inner_rank_one_section_eq a x ha z]
    simp [absolute_value_penalty_apply]
  calc
    proximal_objective (absolute_value_penalty (‖a‖ ^ 2)) ⟪a, x⟫ z
        = (((‖a‖ ^ 2 : ℝ) : EReal) * absolute_value_penalty 1 z) +
            ((((1 / 2 : ℝ) * ‖z - ⟪a, x⟫‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
              simp [proximal_objective_apply, absolute_value_penalty_apply]
    _ = (((‖a‖ ^ 2 : ℝ) : EReal) * absolute_value_penalty 1 z) +
          (((‖a‖ ^ 2 : ℝ) : EReal) *
            (((((1 / 2 : ℝ) * ‖rank_one_section a x (‖a‖ ^ 2) z - x‖ ^ (2 : ℕ)) : ℝ)) :
              EReal)) := by
            rw [hquad]
    _ = (((‖a‖ ^ 2 : ℝ) : EReal) *
          (absolute_value_penalty 1 z +
            (((((1 / 2 : ℝ) * ‖rank_one_section a x (‖a‖ ^ 2) z - x‖ ^ (2 : ℕ)) : ℝ)) :
              EReal))) := by
            rw [EReal.left_distrib_of_nonneg_of_ne_top hs_nonneg hs_top]
    _ = (((‖a‖ ^ 2 : ℝ) : EReal) *
          proximal_objective (absolute_value_penalty 1 ∘ innerSL ℝ a) x
            (rank_one_section a x (‖a‖ ^ 2) z)) := by
            rw [hsection]

/-- The absolute-inner-product proximal objective is its value on the normalized rank-one
section plus half the squared norm of the orthogonal residual. -/
lemma proximal_objective_abs_inner_split (a x u : E) (ha : a ≠ 0) :
    proximal_objective (absolute_value_penalty 1 ∘ innerSL ℝ a) x u =
      proximal_objective (absolute_value_penalty 1 ∘ innerSL ℝ a) x
        (rank_one_section a x (‖a‖ ^ 2) ⟪a, u⟫) +
      (((((1 / 2 : ℝ) * ‖u - rank_one_section a x (‖a‖ ^ 2) ⟪a, u⟫‖ ^ (2 : ℕ)) : ℝ)) :
        EReal) := by
  -- Rewrite the penalty term through the section identity and then split the norm square.
  rw [proximal_objective_apply, proximal_objective_apply,
    absolute_value_penalty_one_comp_innerSL_apply, absolute_value_penalty_one_comp_innerSL_apply,
    inner_rank_one_section_eq a x ha ⟪a, u⟫]
  have hquad :
      ((((1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ)) : ℝ) : EReal) =
        (((((1 / 2 : ℝ) * ‖rank_one_section a x (‖a‖ ^ 2) ⟪a, u⟫ - x‖ ^ (2 : ℕ)) : ℝ)) :
          EReal) +
          (((((1 / 2 : ℝ) * ‖u - rank_one_section a x (‖a‖ ^ 2) ⟪a, u⟫‖ ^ (2 : ℕ)) : ℝ)) :
            EReal) := by
    have hquad_real :
        ((1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ)) =
          (1 / 2 : ℝ) * ‖rank_one_section a x (‖a‖ ^ 2) ⟪a, u⟫ - x‖ ^ (2 : ℕ) +
            (1 / 2 : ℝ) * ‖u - rank_one_section a x (‖a‖ ^ 2) ⟪a, u⟫‖ ^ (2 : ℕ) := by
      nlinarith [rank_one_section_norm_sq_split a x u ha]
    exact_mod_cast hquad_real
  rw [hquad]
  simp [add_left_comm, add_comm]

/-- Replacing a point by its normalized rank-one section point cannot increase the
absolute-inner-product proximal objective. -/
lemma rank_one_section_objective_le (a x u : E) (ha : a ≠ 0) :
    proximal_objective (absolute_value_penalty 1 ∘ innerSL ℝ a) x
        (rank_one_section a x (‖a‖ ^ 2) ⟪a, u⟫) ≤
      proximal_objective (absolute_value_penalty 1 ∘ innerSL ℝ a) x u := by
  have hnonneg_real :
      0 ≤ (1 / 2 : ℝ) * ‖u - rank_one_section a x (‖a‖ ^ 2) ⟪a, u⟫‖ ^ (2 : ℕ) := by
    positivity
  have hnonneg :
      (0 : EReal) ≤
        (((((1 / 2 : ℝ) * ‖u - rank_one_section a x (‖a‖ ^ 2) ⟪a, u⟫‖ ^ (2 : ℕ)) : ℝ)) :
          EReal) := by
    exact_mod_cast hnonneg_real
  -- The split lemma isolates the residual as an explicitly nonnegative term.
  rw [proximal_objective_abs_inner_split a x u ha]
  exact le_add_of_nonneg_right hnonneg

/-- The inner product of an absolute-inner-product proximal minimizer with the nonzero
normal vector minimizes the scalar proximal objective with penalty scaled by its squared norm. -/
lemma pullback_minimizer_maps_to_scalar_minimizer (a x u : E) (ha : a ≠ 0)
    (hu : u ∈ prox[absolute_value_penalty 1 ∘ innerSL ℝ a] x) :
    ⟪a, u⟫ ∈ prox[absolute_value_penalty (‖a‖ ^ 2)] ⟪a, x⟫ := by
  have hs_nonneg : 0 ≤ ((‖a‖ ^ 2 : ℝ) : EReal) := by
    exact_mod_cast sq_nonneg ‖a‖
  rw [mem_proximal_mapping_iff] at hu ⊢
  rw [isMinOn_univ_iff] at hu ⊢
  intro z
  have huz :
      proximal_objective (absolute_value_penalty 1 ∘ innerSL ℝ a) x u ≤
        proximal_objective (absolute_value_penalty 1 ∘ innerSL ℝ a) x
          (rank_one_section a x (‖a‖ ^ 2) z) := hu _
  -- Compare the scalar objectives through the section formula and the section contraction.
  calc
    proximal_objective (absolute_value_penalty (‖a‖ ^ 2)) ⟪a, x⟫ ⟪a, u⟫
        = (((‖a‖ ^ 2 : ℝ) : EReal) *
            proximal_objective (absolute_value_penalty 1 ∘ innerSL ℝ a) x
              (rank_one_section a x (‖a‖ ^ 2) ⟪a, u⟫)) :=
            proximal_objective_abs_inner_on_section a x ha ⟪a, u⟫
    _ ≤ (((‖a‖ ^ 2 : ℝ) : EReal) *
          proximal_objective (absolute_value_penalty 1 ∘ innerSL ℝ a) x u) :=
            mul_le_mul_of_nonneg_left (rank_one_section_objective_le a x u ha) hs_nonneg
    _ ≤ (((‖a‖ ^ 2 : ℝ) : EReal) *
          proximal_objective (absolute_value_penalty 1 ∘ innerSL ℝ a) x
            (rank_one_section a x (‖a‖ ^ 2) z)) :=
          mul_le_mul_of_nonneg_left huz hs_nonneg
    _ = proximal_objective (absolute_value_penalty (‖a‖ ^ 2)) ⟪a, x⟫ z := by
          symm
          exact proximal_objective_abs_inner_on_section a x ha z

/-- Every absolute-inner-product proximal minimizer lies on the normalized rank-one
section above its inner product with the nonzero normal vector. -/
lemma pullback_minimizer_eq_rank_one_section (a x u : E) (ha : a ≠ 0)
    (hu : u ∈ prox[absolute_value_penalty 1 ∘ innerSL ℝ a] x) :
    u = rank_one_section a x (‖a‖ ^ 2) ⟪a, u⟫ := by
  let Tu : E := rank_one_section a x (‖a‖ ^ 2) ⟪a, u⟫
  rw [mem_proximal_mapping_iff, isMinOn_univ_iff] at hu
  have hu_le :
      proximal_objective (absolute_value_penalty 1 ∘ innerSL ℝ a) x u ≤
        proximal_objective (absolute_value_penalty 1 ∘ innerSL ℝ a) x Tu := hu Tu
  have hreal :
      |⟪a, u⟫| + (1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) ≤
        |⟪a, u⟫| + (1 / 2 : ℝ) * ‖Tu - x‖ ^ (2 : ℕ) := by
    -- The penalty terms agree at `u` and its section point, so only the norm terms remain.
    exact EReal.coe_le_coe_iff.mp <| by
      simpa [Tu, proximal_objective_apply, absolute_value_penalty_one_comp_innerSL_apply,
        inner_rank_one_section_eq a x ha ⟪a, u⟫] using hu_le
  have hsq_le : ‖u - x‖ ^ (2 : ℕ) ≤ ‖Tu - x‖ ^ (2 : ℕ) := by
    nlinarith
  have hres_zero : ‖u - Tu‖ ^ (2 : ℕ) = 0 := by
    -- Combined with the orthogonal norm split, the residual square must vanish.
    nlinarith [rank_one_section_norm_sq_split a x u ha]
  have hnorm_zero : ‖u - Tu‖ = 0 := eq_zero_of_pow_eq_zero hres_zero
  have hu_eq_Tu : u - Tu = 0 := norm_eq_zero.mp hnorm_zero
  exact sub_eq_zero.mp hu_eq_Tu

/-- The normalized rank-one section lifts a scalar absolute-value proximal minimizer
to an absolute-inner-product proximal minimizer. -/
lemma scalar_minimizer_lifts_to_pullback_minimizer (a x : E) (ha : a ≠ 0) (z : ℝ)
    (hz : z ∈ prox[absolute_value_penalty (‖a‖ ^ 2)] ⟪a, x⟫) :
    rank_one_section a x (‖a‖ ^ 2) z ∈ prox[absolute_value_penalty 1 ∘ innerSL ℝ a] x := by
  have hs_nonneg : 0 ≤ ((‖a‖ ^ 2 : ℝ) : EReal) := by
    exact_mod_cast sq_nonneg ‖a‖
  have hs_top : ((‖a‖ ^ 2 : ℝ) : EReal) ≠ ⊤ := EReal.coe_ne_top _
  have hs_bot : ((‖a‖ ^ 2 : ℝ) : EReal) ≠ ⊥ := EReal.coe_ne_bot _
  have hs_zero : ((‖a‖ ^ 2 : ℝ) : EReal) ≠ 0 := by
    exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
  rw [mem_proximal_mapping_iff] at hz ⊢
  rw [isMinOn_univ_iff] at hz ⊢
  intro v
  have hscaled :
      (((‖a‖ ^ 2 : ℝ) : EReal) *
        proximal_objective (absolute_value_penalty 1 ∘ innerSL ℝ a) x
          (rank_one_section a x (‖a‖ ^ 2) z)) ≤
        (((‖a‖ ^ 2 : ℝ) : EReal) *
          proximal_objective (absolute_value_penalty 1 ∘ innerSL ℝ a) x v) := by
    -- Compare scalar minimizers first, then return to the pullback objective and divide by `‖a‖²`.
    calc
      (((‖a‖ ^ 2 : ℝ) : EReal) *
          proximal_objective (absolute_value_penalty 1 ∘ innerSL ℝ a) x
            (rank_one_section a x (‖a‖ ^ 2) z)) =
          proximal_objective (absolute_value_penalty (‖a‖ ^ 2)) ⟪a, x⟫ z :=
            (proximal_objective_abs_inner_on_section a x ha z).symm
      _ ≤ proximal_objective (absolute_value_penalty (‖a‖ ^ 2)) ⟪a, x⟫ ⟪a, v⟫ := hz ⟪a, v⟫
      _ = (((‖a‖ ^ 2 : ℝ) : EReal) *
            proximal_objective (absolute_value_penalty 1 ∘ innerSL ℝ a) x
              (rank_one_section a x (‖a‖ ^ 2) ⟪a, v⟫)) :=
            proximal_objective_abs_inner_on_section a x ha ⟪a, v⟫
      _ ≤ (((‖a‖ ^ 2 : ℝ) : EReal) *
            proximal_objective (absolute_value_penalty 1 ∘ innerSL ℝ a) x v) :=
          mul_le_mul_of_nonneg_left (rank_one_section_objective_le a x v ha) hs_nonneg
  have hdiv :
      ((((‖a‖ ^ 2 : ℝ) : EReal) *
          proximal_objective (absolute_value_penalty 1 ∘ innerSL ℝ a) x
            (rank_one_section a x (‖a‖ ^ 2) z)) / ((‖a‖ ^ 2 : ℝ) : EReal)) ≤
        ((((‖a‖ ^ 2 : ℝ) : EReal) *
            proximal_objective (absolute_value_penalty 1 ∘ innerSL ℝ a) x v) /
            ((‖a‖ ^ 2 : ℝ) : EReal)) :=
    EReal.monotone_div_right_of_nonneg hs_nonneg hscaled
  rw [mul_comm (((‖a‖ ^ 2 : ℝ) : EReal))
        (proximal_objective (absolute_value_penalty 1 ∘ innerSL ℝ a) x
          (rank_one_section a x (‖a‖ ^ 2) z)),
    mul_comm (((‖a‖ ^ 2 : ℝ) : EReal))
      (proximal_objective (absolute_value_penalty 1 ∘ innerSL ℝ a) x v),
    ← EReal.mul_div_right,
    ← EReal.mul_div_right,
    EReal.div_mul_cancel hs_bot hs_top hs_zero,
    EReal.div_mul_cancel hs_bot hs_top hs_zero] at hdiv
  exact hdiv

/-- For a nonzero normal vector, the absolute-inner-product proximal set is the image
of the scaled scalar absolute-value proximal set under the normalized rank-one section. -/
theorem prox_abs_inner_eq_image_scalar_prox (a x : E) (ha : a ≠ 0) :
    prox[absolute_value_penalty 1 ∘ innerSL ℝ a] x =
      (fun z : ℝ ↦ rank_one_section a x (‖a‖ ^ 2) z) ''
        prox[absolute_value_penalty (‖a‖ ^ 2)] ⟪a, x⟫ := by
  ext u
  constructor
  · intro hu
    rw [Set.mem_image]
    refine ⟨⟪a, u⟫, pullback_minimizer_maps_to_scalar_minimizer a x u ha hu, ?_⟩
    simpa using (pullback_minimizer_eq_rank_one_section a x u ha hu).symm
  · rintro ⟨z, hz, rfl⟩
    exact scalar_minimizer_lifts_to_pullback_minimizer a x ha z hz

/-- For a nonzero normal vector, the absolute-inner-product proximal set is the singleton
containing the base point corrected in the normal direction by scalar soft thresholding. -/
theorem prox_abs_inner_eq_singleton_soft_thresholding_correction
    (a x : E) (ha : a ≠ 0) :
    prox[absolute_value_penalty 1 ∘ innerSL ℝ a] x =
      {x + (((soft_thresholding (‖a‖ ^ 2) ⟪a, x⟫ - ⟪a, x⟫) / ‖a‖ ^ 2) • a)} := by
  calc
    prox[absolute_value_penalty 1 ∘ innerSL ℝ a] x
        = (fun z : ℝ ↦ rank_one_section a x (‖a‖ ^ 2) z) ''
            prox[absolute_value_penalty (‖a‖ ^ 2)] ⟪a, x⟫ :=
          prox_abs_inner_eq_image_scalar_prox a x ha
    _ = (fun z : ℝ ↦ rank_one_section a x (‖a‖ ^ 2) z) ''
          ({soft_thresholding (‖a‖ ^ 2) ⟪a, x⟫} : Set ℝ) := by
            congr 1
            simpa using prox_absolute_value_penalty_eq_singleton_soft_thresholding
              (‖a‖ ^ 2) (sq_nonneg ‖a‖) ⟪a, x⟫
    _ = {rank_one_section a x (‖a‖ ^ 2) (soft_thresholding (‖a‖ ^ 2) ⟪a, x⟫)} := by
          simp
    _ = {x + (((soft_thresholding (‖a‖ ^ 2) ⟪a, x⟫ - ⟪a, x⟫) / ‖a‖ ^ 2) • a)} := by
          simp [rank_one_section]

end

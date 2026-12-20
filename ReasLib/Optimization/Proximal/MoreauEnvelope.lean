/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Ring
public import ReasLib.Data.EReal.Infimum
public import ReasLib.Optimization.Proximal.Envelope
public import ReasLib.Optimization.Proximal.Existence
public import ReasLib.Optimization.Proximal.Optimality
public import ReasLib.Optimization.Proximal.Affine
public import ReasLib.Analysis.Convex.FunctionScaling
public import ReasLib.Analysis.Convex.Function
public import ReasLib.Analysis.Calculus.LSmooth
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import ReasLib.Analysis.Convex.InfimalConvolution.Smooth

/-!
# Proximal mappings and gradients of Moreau envelopes

For a proper lower semicontinuous convex function, the proximal point of a
positively scaled Moreau envelope lies on the segment from the input to a
proximal point of the original function at a combined scale. The formula
follows by completing the square in the two nested minimizations.

The real-valued envelope with parameter `μ > 0` has gradient `(x - u) / μ`,
where `u` is the proximal point of `μ • f` at `x`. The module bounds the
first-order remainder by a quadratic and proves global `1 / μ`-smoothness
on proper real inner-product spaces.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 6.
-/

@[expose] public section

section

universe u

noncomputable section

open scoped Pointwise
open scoped Gradient
open AffineMap



section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
variable (f : E → EReal) (μ : PosReal)

/-- The outer penalized objective with quadratic coefficient
`1 / (2 (μ + 1))` associated to `f` at the base point `x`. -/
def outer_moreau_penalty (x : E) : E → EReal :=
  fun y ↦ f y +
    (((1 / (2 * ((μ + 1 : PosReal) : ℝ)) * ‖x - y‖ ^ (2 : ℕ) : ℝ) : EReal))

/-- Evaluating the outer penalty gives the expected sum of `f` and the
`(μ + 1)⁻¹` quadratic term. -/
@[simp] lemma outer_moreau_penalty_apply (x y : E) :
    outer_moreau_penalty (f := f) (μ := μ) x y =
      f y + (((1 / (2 * ((μ + 1 : PosReal) : ℝ)) * ‖x - y‖ ^ (2 : ℕ) : ℝ) : EReal)) := by
  rfl

/-- the affine point minimizing the inner quadratic subproblem lies on the
segment from `x` to `y`, and its displacement from `y` is the expected scaled copy of `x - y`. -/
lemma lineMap_sub_right_for_moreau (x y : E) :
    lineMap x y (1 / (((μ + 1 : PosReal) : ℝ))) - y =
      ((μ : ℝ) / (((μ + 1 : PosReal) : ℝ))) • (x - y) := by
  -- Rewrite the affine interpolation point as `x + t • (y - x)` and collect coefficients.
  have hcoeff : 1 - (1 / (((μ + 1 : PosReal) : ℝ))) =
      ((μ : ℝ) / (((μ + 1 : PosReal) : ℝ))) := by
    have hpos : (0 : ℝ) < (((μ + 1 : PosReal) : ℝ)) := by
      simpa using add_pos μ.2 zero_lt_one
    have hden : (((μ + 1 : PosReal) : ℝ)) ≠ 0 := hpos.ne'
    field_simp [hden]
    simp
  rw [AffineMap.lineMap_apply_module']
  calc
    (1 / (((μ + 1 : PosReal) : ℝ))) • (y - x) + x - y
        = (1 - (1 / (((μ + 1 : PosReal) : ℝ)))) • (x - y) := by
            module
    _ = ((μ : ℝ) / (((μ + 1 : PosReal) : ℝ))) • (x - y) := by
        rw [hcoeff]

/-- The affine interpolation point at parameter `1 / (μ + 1)` has displacement
from `x` equal to `(1 / (μ + 1)) • (y - x)`. -/
lemma lineMap_sub_left_for_moreau (x y : E) :
    lineMap x y (1 / (((μ + 1 : PosReal) : ℝ))) - x =
      (1 / (((μ + 1 : PosReal) : ℝ))) • (y - x) := by
  -- This is the direct affine-line formula specialized to the module setting.
  rw [AffineMap.lineMap_apply_module']
  module

/-- after evaluating the inner quadratic minimizer, the two endpoint
quadratic terms collapse to the single outer penalty `‖x - y‖² / (2 (μ + 1))`. -/
lemma scaled_square_factor_for_moreau (n : ℝ) :
    (1 / (2 * (μ : ℝ))) * (((μ : ℝ) / (((μ + 1 : PosReal) : ℝ)) * n) ^ (2 : ℕ)) +
      (1 / 2 : ℝ) * ((1 / (((μ + 1 : PosReal) : ℝ)) * n) ^ (2 : ℕ)) =
      (1 / (2 * (((μ + 1 : PosReal) : ℝ))) : ℝ) * n ^ (2 : ℕ) := by
  -- The coefficient identity is scalar algebra once the common factor `n²` is exposed.
  have hμ : (0 : ℝ) < (μ : ℝ) := μ.2
  have hmu1 : (0 : ℝ) < (((μ + 1 : PosReal) : ℝ)) := by
    simpa using add_pos μ.2 zero_lt_one
  field_simp [hμ.ne', hmu1.ne']
  simp
  ring

/-- the cross term in the completed-square expansion vanishes because the
inner quadratic minimizer satisfies the first-order balance equation. -/
lemma cross_factor_for_moreau (r : ℝ) :
    (1 / (μ : ℝ)) * (((μ : ℝ) / (((μ + 1 : PosReal) : ℝ))) * r) -
      (1 / (((μ + 1 : PosReal) : ℝ))) * r = 0 := by
  -- The two coefficients cancel after clearing the positive denominator `μ`.
  have hμ : (0 : ℝ) < (μ : ℝ) := μ.2
  field_simp [hμ.ne']
  ring

/-- the remaining quadratic term after completing the square has
coefficient `(μ + 1) / (2 μ)`. -/
lemma residual_factor_for_moreau (n : ℝ) :
    (1 / (2 * (μ : ℝ))) * n + (1 / 2 : ℝ) * n =
      ((((μ + 1 : PosReal) : ℝ) / (2 * (μ : ℝ))) : ℝ) * n := by
  -- This is the scalar coefficient identity for the residual square.
  have hμ : (0 : ℝ) < (μ : ℝ) := μ.2
  field_simp [hμ.ne']
  simp [add_comm]

/-- The affine transport `v ↦ x + (μ + 1) • (v - x)` sends the interpolation
point `lineMap x y (1 / (μ + 1))` to `y`. -/
lemma transport_lineMap_eq_of_moreau (x y : E) :
    x + (((μ + 1 : PosReal) : ℝ)) •
        (lineMap x y (1 / (((μ + 1 : PosReal) : ℝ))) - x) = y := by
  -- Rewrite the transported displacement using the explicit `lineMap` difference formula.
  rw [lineMap_sub_left_for_moreau (μ := μ) x y]
  have hmu1_pos : 0 < (((μ + 1 : PosReal) : ℝ)) := by
    simpa using add_pos μ.2 zero_lt_one
  have hmu1_ne : ((((μ + 1 : PosReal) : ℝ)) ≠ 0) := hmu1_pos.ne'
  have hmu1 :
      (((μ + 1 : PosReal) : ℝ)) * (1 / (((μ + 1 : PosReal) : ℝ))) = 1 := by
    field_simp [hmu1_ne]
  rw [smul_smul, hmu1, one_smul]
  abel

/-- the affine transport `T v = x + (μ + 1) • (v - x)` converts the
residual displacement from `lineMap x y (1 / (μ + 1))` into the direct displacement from `y`. -/
lemma transport_sub_eq_smul_of_moreau (x v y : E) :
    (x + (((μ + 1 : PosReal) : ℝ)) • (v - x)) - y =
      (((μ + 1 : PosReal) : ℝ)) •
        (v - lineMap x y (1 / (((μ + 1 : PosReal) : ℝ)))) := by
  -- Expand the affine interpolation point and pull out the common scale `(μ + 1)`.
  rw [AffineMap.lineMap_apply_module']
  have hmu1_pos : 0 < (((μ + 1 : PosReal) : ℝ)) := by
    simpa using add_pos μ.2 zero_lt_one
  have hscale :
      (((μ + 1 : PosReal) : ℝ)) * (1 / (((μ + 1 : PosReal) : ℝ))) = 1 := by
    field_simp [hmu1_pos.ne']
  calc
    (x + (((μ + 1 : PosReal) : ℝ)) • (v - x)) - y
        = (((μ + 1 : PosReal) : ℝ)) • (v - x) - (y - x) := by
            module
    _ = (((μ + 1 : PosReal) : ℝ)) • (v - x) -
          ((((μ + 1 : PosReal) : ℝ)) * (1 / (((μ + 1 : PosReal) : ℝ)))) • (y - x) := by
            rw [hscale, one_smul]
    _ = (((μ + 1 : PosReal) : ℝ)) •
          ((v - x) - (1 / (((μ + 1 : PosReal) : ℝ))) • (y - x)) := by
            module
    _ = (((μ + 1 : PosReal) : ℝ)) •
          (v - ((1 / (((μ + 1 : PosReal) : ℝ))) • (y - x) + x)) := by
            module
    _ = (((μ + 1 : PosReal) : ℝ)) •
          (v - lineMap x y (1 / (((μ + 1 : PosReal) : ℝ)))) := by
            rw [AffineMap.lineMap_apply_module']

/-- after the affine transport `T`, the residual Moreau-envelope
coefficient is exactly the completed-square coefficient `(μ + 1) / (2 μ)`. -/
lemma transported_square_factor_for_moreau (n : ℝ) :
    (1 / (2 * ((μ : ℝ) * (((μ + 1 : PosReal) : ℝ))))) *
        ((((μ + 1 : PosReal) : ℝ) * n) ^ (2 : ℕ)) =
      ((((μ + 1 : PosReal) : ℝ) / (2 * (μ : ℝ))) : ℝ) * n ^ (2 : ℕ) := by
  -- This is the scalar coefficient identity after substituting `T v - y = (μ + 1) (v - z)`.
  have hμ : (0 : ℝ) < (μ : ℝ) := μ.2
  have hmu1 : (0 : ℝ) < (((μ + 1 : PosReal) : ℝ)) := by
    simpa using add_pos μ.2 zero_lt_one
  field_simp [hμ.ne', hmu1.ne']

/-- The weighted sum of squared distances from `v` to `x` and `y` equals a constant
plus a weighted squared distance from `v` to `lineMap x y (1 / (μ + 1))`. -/
lemma moreau_two_stage_quadratic_eq_completed_square (x v y : E) :
    (1 / (2 * (μ : ℝ))) * ‖v - y‖ ^ (2 : ℕ) + (1 / 2 : ℝ) * ‖v - x‖ ^ (2 : ℕ) =
      (1 / (2 * (((μ + 1 : PosReal) : ℝ)))) * ‖x - y‖ ^ (2 : ℕ) +
        ((((μ + 1 : PosReal) : ℝ) / (2 * (μ : ℝ))) *
          ‖v - lineMap x y (1 / (((μ + 1 : PosReal) : ℝ)))‖ ^ (2 : ℕ)) := by
  let z : E := lineMap x y (1 / (((μ + 1 : PosReal) : ℝ)))
  -- Expand both quadratic terms around the inner minimizer `z`.
  have hvy := quadratic_translate_identity y z v
  have hvx := quadratic_translate_identity x z v
  have hvy' :
      (1 / (2 * (μ : ℝ))) * ‖v - y‖ ^ (2 : ℕ) =
        (1 / (2 * (μ : ℝ))) * ‖z - y‖ ^ (2 : ℕ) +
          (1 / (μ : ℝ)) * inner ℝ (z - y) (v - z) +
          (1 / (2 * (μ : ℝ))) * ‖v - z‖ ^ (2 : ℕ) := by
    have hvy0 := congrArg (fun t : ℝ ↦ (1 / (μ : ℝ)) * t) hvy
    simpa [mul_add, mul_assoc, mul_left_comm, mul_comm] using hvy0
  have hzy : z - y = ((μ : ℝ) / (((μ + 1 : PosReal) : ℝ))) • (x - y) := by
    simpa [z] using lineMap_sub_right_for_moreau (μ := μ) x y
  have hzx : z - x = (1 / (((μ + 1 : PosReal) : ℝ))) • (y - x) := by
    simpa [z] using lineMap_sub_left_for_moreau (μ := μ) x y
  have hcross :
      (1 / (μ : ℝ)) * inner ℝ (z - y) (v - z) + inner ℝ (z - x) (v - z) = 0 := by
    -- The first-order condition for the inner variable cancels the mixed term.
    rw [hzy, hzx, inner_smul_left, inner_smul_left]
    have hyx : y - x = -(x - y) := by
      abel
    rw [hyx, inner_neg_left]
    simpa [sub_eq_add_neg, mul_assoc, mul_left_comm, mul_comm] using
      cross_factor_for_moreau (μ := μ) (inner ℝ (x - y) (v - z))
  have hconst :
      (1 / (2 * (μ : ℝ))) * ‖z - y‖ ^ (2 : ℕ) + (1 / 2 : ℝ) * ‖z - x‖ ^ (2 : ℕ) =
        (1 / (2 * (((μ + 1 : PosReal) : ℝ)))) * ‖x - y‖ ^ (2 : ℕ) := by
    -- The endpoint terms collapse to the outer penalty on `y`.
    rw [hzy, hzx, norm_smul, norm_smul, norm_sub_rev]
    have hμ : (0 : ℝ) < (μ : ℝ) := μ.2
    have hmu1 : (0 : ℝ) < (((μ + 1 : PosReal) : ℝ)) := by
      simpa using add_pos μ.2 zero_lt_one
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (div_pos hμ hmu1),
      abs_of_pos (one_div_pos.mpr hmu1)]
    simpa [norm_sub_rev] using scaled_square_factor_for_moreau (μ := μ) ‖x - y‖
  have hcoeff_v :
      (1 / (2 * (μ : ℝ))) * ‖v - z‖ ^ (2 : ℕ) + (1 / 2 : ℝ) * ‖v - z‖ ^ (2 : ℕ) =
        ((((μ + 1 : PosReal) : ℝ) / (2 * (μ : ℝ))) : ℝ) * ‖v - z‖ ^ (2 : ℕ) := by
    -- The remaining square collects the residual coefficient.
    simpa using residual_factor_for_moreau (μ := μ) (‖v - z‖ ^ (2 : ℕ))
  linarith [hvy', hvx, hcross, hconst, hcoeff_v]

/-- minimizing the scaled proximal objective is equivalent to minimizing
the outer penalty `y ↦ f y + ‖x - y‖² / (2 μ)`. -/
lemma mem_scaled_prox_iff_isMinOn_moreau_penalty {x u : E} :
    u ∈ prox[((μ : EReal) • f)] x ↔
      IsMinOn (fun v : E ↦ f v + ((((1 / (2 * μ) : ℝ) * ‖x - v‖ ^ (2 : ℕ)) : ℝ) : EReal))
        Set.univ u := by
  constructor
  · intro hu
    -- The forward direction is the owner-level bridge from Definition 6.7.
    exact isMinOn_moreau_penalty_of_mem_scaled_prox hu
  · intro hu
    -- The reverse direction rebuilds the scaled proximal inequality from the divided objective.
    rw [mem_proximal_mapping_iff, isMinOn_univ_iff]
    rw [isMinOn_univ_iff] at hu
    intro v
    have huv_div :
        proximal_objective (((μ : EReal) • f)) x u / ((μ : ℝ) : EReal) ≤
          proximal_objective (((μ : EReal) • f)) x v / ((μ : ℝ) : EReal) := by
      rw [scaled_proximal_objective_div_eq_moreau_penalty,
        scaled_proximal_objective_div_eq_moreau_penalty]
      exact hu v
    have hμ_nonneg : 0 ≤ ((μ : ℝ) : EReal) := by
      exact_mod_cast μ.2.le
    have hμ_top : ((μ : ℝ) : EReal) ≠ ⊤ := EReal.coe_ne_top _
    have hμ_bot : ((μ : ℝ) : EReal) ≠ ⊥ := EReal.coe_ne_bot _
    have hμ_zero : ((μ : ℝ) : EReal) ≠ 0 := by
      exact_mod_cast μ.2.ne'
    have huv := mul_le_mul_of_nonneg_right huv_div hμ_nonneg
    rw [EReal.div_mul_cancel hμ_bot hμ_top hμ_zero,
      EReal.div_mul_cancel hμ_bot hμ_top hμ_zero] at huv
    exact huv

/-- scaling the outer penalty by `μ + 1` turns it into the proximal
objective of the scaled function `((μ + 1) • f)` at `x`. -/
lemma scaled_outer_moreau_penalty_eq_scaled_proximal_objective (x y : E) :
    (((μ + 1 : PosReal) : EReal) • outer_moreau_penalty (f := f) (μ := μ) x) y =
      proximal_objective (((((μ + 1 : PosReal) : ℝ) : EReal) • f)) x y := by
  -- Expand both owners and isolate the quadratic coefficient under the positive scalar `μ + 1`.
  rw [Pi.smul_apply, outer_moreau_penalty_apply, proximal_objective_apply, smul_eq_mul]
  have hμ1_nonneg : (0 : EReal) ≤ (((μ + 1 : PosReal) : ℝ) : EReal) := by
    exact_mod_cast (show 0 ≤ ((μ + 1 : PosReal) : ℝ) by exact le_of_lt (μ + 1).2)
  have hμ1_ne_top : ((((μ + 1 : PosReal) : ℝ) : EReal)) ≠ ⊤ := EReal.coe_ne_top _
  rw [EReal.left_distrib_of_nonneg_of_ne_top hμ1_nonneg hμ1_ne_top]
  congr 1
  rw [norm_sub_rev]
  have hcoeff :
      (((μ + 1 : PosReal) : ℝ) *
          ((1 / (2 * (((μ + 1 : PosReal) : ℝ))) * ‖y - x‖ ^ (2 : ℕ)))) =
        ((1 / 2 : ℝ) * ‖y - x‖ ^ (2 : ℕ)) := by
    have hmu1_ne : (((μ + 1 : PosReal) : ℝ)) ≠ 0 := by
      have hmu1_pos : 0 < (((μ + 1 : PosReal) : ℝ)) := by
        simpa using add_pos μ.2 zero_lt_one
      exact ne_of_gt hmu1_pos
    field_simp [hmu1_ne]
  exact_mod_cast hcoeff

/-- on the effective domain of `g`, the proximal objective has the
expected real-valued form `g.toReal + (1 / 2) ‖z - x‖²`. -/
lemma proximal_objective_toReal_eq_on_effective_domain
    (g : E → EReal) (x z : E) (hbot : g z ≠ ⊥) (hz : z ∈ effective_domain g) :
    (proximal_objective g x z).toReal = (g z).toReal + (1 / 2 : ℝ) * ‖z - x‖ ^ (2 : ℕ) := by
  -- On the effective domain, both summands are finite, so `toReal` distributes over the sum.
  rw [proximal_objective_apply, EReal.toReal_add]
  · simpa using EReal.toReal_coe ((1 / 2 : ℝ) * ‖z - x‖ ^ (2 : ℕ))
  · exact (mem_effective_domain.mp hz).ne
  · exact hbot
  · exact EReal.coe_ne_top _
  · exact EReal.coe_ne_bot _

/-- every translated quadratic penalty with a nonnegative coefficient is
convex as an extended-real-valued function. -/
lemma translated_quadratic_penalty_is_convex_function
    (x : E) (a : ℝ) (ha : 0 ≤ a) :
    is_convex_function (fun z : E ↦ (((a * ‖z - x‖ ^ (2 : ℕ) : ℝ) : EReal))) := by
  -- First package the centered quadratic `z ↦ a ‖z‖²`, then translate it by `x`.
  have hnorm_sq : ConvexOn ℝ Set.univ (fun z : E ↦ ‖z‖ ^ (2 : ℕ)) :=
    convexOn_univ_norm.pow (fun z _ ↦ norm_nonneg z) 2
  let q0 : E → EReal := fun z ↦ (((a * ‖z‖ ^ (2 : ℕ) : ℝ) : EReal))
  have hdom : effective_domain q0 = Set.univ := by
    ext z
    constructor
    · intro _
      simp
    · intro _
      change q0 z < ⊤
      exact EReal.coe_lt_top (a * ‖z‖ ^ (2 : ℕ))
  have hbase : is_convex_function q0 := by
    -- The centered quadratic is everywhere finite, so the Chapter 2 `toReal` bridge applies on
    -- the whole space.
    refine (is_convex_function_iff_convexOn_toReal ?_).2 ?_
    · intro z hz
      simpa [q0] using (EReal.coe_ne_bot (a * ‖z‖ ^ (2 : ℕ)))
    · rw [hdom]
      simpa [q0] using! hnorm_sq.smul ha
  simpa [q0, sub_eq_add_neg] using
    is_convex_function_precompose_linearMap_add hbase (LinearMap.id : E →ₗ[ℝ] E) (-x)

/-- adding the quadratic penalty keeps a proper closed convex function
proper, closed, and convex. -/
lemma proximal_objective_proper_closed_convex_of_proper_closed_convex
    (g : E → EReal) (x : E) (hg_proper : IsProperExtendedRealFunction g)
    (hg_closed : LowerSemicontinuous g) (hg_convex : is_convex_function g) :
    IsProperExtendedRealFunction (proximal_objective g x) ∧
      LowerSemicontinuous (proximal_objective g x) ∧
      is_convex_function (proximal_objective g x) := by
  -- Properness and lower semicontinuity are owner-level consequences of the same properties for
  -- `g`; convexity comes from adding the translated quadratic penalty to `g`.
  have hproper : IsProperExtendedRealFunction (proximal_objective g x) := by
    refine ⟨?_, ?_⟩
    · intro z
      rw [proximal_objective_apply, EReal.add_ne_bot_iff]
      exact ⟨hg_proper.ne_bot z, EReal.coe_ne_bot _⟩
    · rcases hg_proper.effective_domain_nonempty with ⟨z, hz⟩
      refine ⟨z, ?_⟩
      rw [mem_effective_domain, proximal_objective_apply]
      exact EReal.add_lt_top (mem_effective_domain.mp hz).ne (EReal.coe_ne_top _)
  have hclosed : LowerSemicontinuous (proximal_objective g x) :=
    lowerSemicontinuous_proximal_objective hg_closed x
  have hquad :
      is_convex_function
        (fun z : E ↦ ((((1 / 2 : ℝ) * ‖z - x‖ ^ (2 : ℕ) : ℝ) : EReal))) :=
    translated_quadratic_penalty_is_convex_function (x := x) (a := 1 / 2) (by norm_num)
  let F : Fin 2 → E → EReal := fun i ↦
    if i = 0 then g else fun z ↦ ((((1 / 2 : ℝ) * ‖z - x‖ ^ (2 : ℕ) : ℝ) : EReal))
  have hF : ∀ i : Fin 2, is_convex_function (F i) := by
    intro i
    fin_cases i
    · dsimp [F]
      simpa using hg_convex
    · dsimp [F]
      simpa using hquad
  have hF_ne_bot : ∀ i ∈ Finset.univ, ∀ z, F i z ≠ ⊥ := by
    intro i _ z
    fin_cases i
    · simpa [F] using hg_proper.ne_bot z
    · dsimp [F]
      simpa only [← EReal.coe_pow, ← EReal.coe_mul] using
        EReal.coe_ne_bot ((1 / 2 : ℝ) * ‖z - x‖ ^ (2 : ℕ))
  have hconvex : is_convex_function (proximal_objective g x) := by
    -- The proximal objective is the sum of `g` and the canonical quadratic penalty.
    have hsum :=
      is_convex_function_finset_nonneg_weighted_sum (s := Finset.univ) (f := F)
        (fun i _ ↦ hF i) hF_ne_bot (fun _ ↦ (1 : NNReal))
    simpa [proximal_objective_apply, F, Fin.sum_univ_two] using hsum
  exact ⟨hproper, hclosed, hconvex⟩

/-- for fixed `y`, the two-stage Moreau integrand equals the outer
penalty plus the transported residual kernel. -/
lemma two_stage_moreau_integrand_eq_outer_kernel (x v y : E) :
    f y + (((1 / (2 * μ) : ℝ) * ‖v - y‖ ^ (2 : ℕ) : ℝ) : EReal) +
        (((1 / 2 : ℝ) * ‖v - x‖ ^ (2 : ℕ) : ℝ) : EReal) =
      outer_moreau_penalty (f := f) (μ := μ) x y +
        (((1 / (2 * ((μ : ℝ) * (((μ + 1 : PosReal) : ℝ)))) : ℝ) *
            ‖(x + (((μ + 1 : PosReal) : ℝ)) • (v - x)) - y‖ ^ (2 : ℕ) : ℝ) : EReal) := by
  let z : E := lineMap x y (1 / (((μ + 1 : PosReal) : ℝ)))
  let a : ℝ := (1 / (2 * (μ : ℝ))) * ‖v - y‖ ^ (2 : ℕ)
  let b : ℝ := (1 / 2 : ℝ) * ‖v - x‖ ^ (2 : ℕ)
  let c : ℝ := (1 / (2 * (((μ + 1 : PosReal) : ℝ)))) * ‖x - y‖ ^ (2 : ℕ)
  let d : ℝ :=
    (1 / (2 * ((μ : ℝ) * (((μ + 1 : PosReal) : ℝ)))) : ℝ) *
      ‖(x + (((μ + 1 : PosReal) : ℝ)) • (v - x)) - y‖ ^ (2 : ℕ)
  have htransport :
      ((((μ + 1 : PosReal) : ℝ) / (2 * (μ : ℝ))) : ℝ) * ‖v - z‖ ^ (2 : ℕ) = d := by
    -- Rewrite the transported residual square using the affine transport identity.
    rw [show d =
        (1 / (2 * ((μ : ℝ) * (((μ + 1 : PosReal) : ℝ)))) : ℝ) *
          ‖(x + (((μ + 1 : PosReal) : ℝ)) • (v - x)) - y‖ ^ (2 : ℕ) by rfl]
    rw [transport_sub_eq_smul_of_moreau (μ := μ) x v y]
    rw [norm_smul]
    have hmu1_pos : 0 < (((μ + 1 : PosReal) : ℝ)) := by
      simpa using add_pos μ.2 zero_lt_one
    rw [Real.norm_eq_abs, abs_of_pos hmu1_pos]
    simpa [z] using (transported_square_factor_for_moreau (μ := μ) (‖v - z‖)).symm
  have hreal : a + b = c + d := by
    -- Complete the square in `v` and then rewrite the residual by affine transport.
    calc
      a + b
          = (1 / (2 * (((μ + 1 : PosReal) : ℝ)))) * ‖x - y‖ ^ (2 : ℕ) +
              ((((μ + 1 : PosReal) : ℝ) / (2 * (μ : ℝ))) : ℝ) *
                ‖v - z‖ ^ (2 : ℕ) := by
              simpa [a, b, c, z] using
                moreau_two_stage_quadratic_eq_completed_square (μ := μ) x v y
      _ = c + d := by
            simpa [c] using congrArg (fun t : ℝ ↦ c + t) htransport
  have hreal_ereal :
      (((a + b : ℝ)) : EReal) = (((c + d : ℝ)) : EReal) := by
    exact congrArg (fun t : ℝ ↦ ((t : ℝ) : EReal)) hreal
  -- Package the real completed-square identity back into the `EReal` integrand.
  calc
    (f y + ((a : ℝ) : EReal)) + ((b : ℝ) : EReal)
        = f y + (((a + b : ℝ)) : EReal) := by
            simp [add_assoc, EReal.coe_add]
    _ = f y + (((c + d : ℝ)) : EReal) := by
          rw [hreal_ereal]
    _ = (f y + ((c : ℝ) : EReal)) + ((d : ℝ) : EReal) := by
          simp [add_assoc, EReal.coe_add]
    _ = outer_moreau_penalty (f := f) (μ := μ) x y + ((d : ℝ) : EReal) := by
          rw [outer_moreau_penalty_apply]

/-- the proximal objective of the Moreau envelope is the Moreau envelope
of the outer penalty after the affine transport `v ↦ x + (μ + 1) • (v - x)`. -/
lemma proximal_objective_moreau_envelope_eq_outer_moreau_envelope
    (x v : E) :
    let ν : PosReal :=
      ⟨(μ : ℝ) * (((μ + 1 : PosReal) : ℝ)),
        by
          have hμ : (0 : ℝ) < (μ : ℝ) := μ.2
          have hmu1 : (0 : ℝ) < (((μ + 1 : PosReal) : ℝ)) := by
            simpa using add_pos hμ zero_lt_one
          exact mul_pos hμ hmu1⟩
    let T : E → E := fun z ↦ x + (((μ + 1 : PosReal) : ℝ)) • (z - x)
    proximal_objective (M[μ, f]) x v = M[ν, outer_moreau_penalty (f := f) (μ := μ) x] (T v) := by
  -- Route correction: rewrite the transport pointwise under the infimum instead of searching for
  -- a coarser global Moreau-envelope identity.
  dsimp
  rw [moreau_envelope_apply, moreau_envelope_apply]
  let c : ℝ := (1 / 2 : ℝ) * ‖v - x‖ ^ (2 : ℕ)
  change
    (⨅ u : E, f u + ((((1 / (2 * μ) : ℝ) * ‖v - u‖ ^ (2 : ℕ) : ℝ) : EReal))) + (c : EReal) =
      ⨅ u : E,
        outer_moreau_penalty (f := f) (μ := μ) x u +
          (((1 / (2 * ((μ : ℝ) * (((μ + 1 : PosReal) : ℝ)))) : ℝ) *
              ‖(x + (((μ + 1 : PosReal) : ℝ)) • (v - x)) - u‖ ^ (2 : ℕ) : ℝ) : EReal)
  rw [iInf_add_real_eq]
  -- The completed-square identity now closes the pointwise integrand comparison.
  refine iInf_congr fun y ↦ ?_
  simpa [c] using two_stage_moreau_integrand_eq_outer_kernel (f := f) (μ := μ) x v y

/-- the outer penalty is the positive inverse scaling of the proximal
objective of `((μ + 1) • f)` at `x`. -/
lemma outer_moreau_penalty_eq_inv_scaled_proximal_objective (x : E) :
    outer_moreau_penalty (f := f) (μ := μ) x =
      ((((μ + 1 : PosReal)⁻¹ : PosReal) : EReal) •
        (fun z : E ↦ proximal_objective ((((μ + 1 : PosReal) : ℝ) : EReal) • f) x z)) := by
  -- Rewrite the outer penalty as the inverse scaling of the already identified proximal
  -- objective for `((μ + 1) • f)`.
  ext z
  have hμ1_pos : (0 : ℝ) < ((μ + 1 : PosReal) : ℝ) := by
    simpa using add_pos μ.2 zero_lt_one
  let a : EReal := ((μ + 1 : PosReal) : EReal)
  have ha_bot : a ≠ ⊥ := by
    dsimp [a]
    exact EReal.coe_ne_bot _
  have ha_top : a ≠ ⊤ := by
    dsimp [a]
    exact EReal.coe_ne_top _
  have ha_zero : a ≠ 0 := by
    dsimp [a]
    exact_mod_cast hμ1_pos.ne'
  rw [Pi.smul_apply]
  have hs := scaled_outer_moreau_penalty_eq_scaled_proximal_objective
    (f := f) (μ := μ) x z
  rw [Pi.smul_apply, smul_eq_mul] at hs
  rw [smul_eq_mul]
  rw [eq_comm]
  have hdiv :
      (((μ + 1 : PosReal) : EReal))⁻¹ *
          proximal_objective ((((μ + 1 : PosReal) : ℝ) : EReal) • f) x z =
        proximal_objective ((((μ + 1 : PosReal) : ℝ) : EReal) • f) x z / a := by
    simpa [a] using
      (EReal.div_eq_inv_mul
        (proximal_objective ((((μ + 1 : PosReal) : ℝ) : EReal) • f) x z) a).symm
  calc
    (((μ + 1 : PosReal) : EReal))⁻¹ *
        proximal_objective ((((μ + 1 : PosReal) : ℝ) : EReal) • f) x z
        = proximal_objective ((((μ + 1 : PosReal) : ℝ) : EReal) • f) x z / a := hdiv
    _ = outer_moreau_penalty (f := f) (μ := μ) x z := by
          exact (EReal.div_eq_iff ha_bot ha_top ha_zero).2 (by simpa [a, mul_comm] using hs.symm)

/-- the outer penalty remains proper, closed, and convex under the same
owner hypotheses as `f`. -/
lemma outer_moreau_penalty_proper_closed_convex {x : E}
    (hf_proper : IsProperExtendedRealFunction f) (hf_closed : LowerSemicontinuous f)
    (hf_convex : is_convex_function f) :
    IsProperExtendedRealFunction (outer_moreau_penalty (f := f) (μ := μ) x) ∧
      LowerSemicontinuous (outer_moreau_penalty (f := f) (μ := μ) x) ∧
      is_convex_function (outer_moreau_penalty (f := f) (μ := μ) x) := by
  -- Package the scaled source function first, then package its proximal objective, and finally
  -- scale back by the positive inverse factor from the preceding identity.
  rcases
      scaled_function_proper_closed_convex_of_pos f hf_proper hf_closed hf_convex (μ + 1) with
    ⟨hscaled_proper, hscaled_closed, hscaled_convex⟩
  rcases
      proximal_objective_proper_closed_convex_of_proper_closed_convex
        ((((μ + 1 : PosReal) : ℝ) : EReal) • f) x
        hscaled_proper hscaled_closed hscaled_convex with
    ⟨hprox_proper, hprox_closed, hprox_convex⟩
  simpa [outer_moreau_penalty_eq_inv_scaled_proximal_objective (f := f) (μ := μ) (x := x)] using
    (scaled_function_proper_closed_convex_of_pos
      (fun z : E ↦ proximal_objective ((((μ + 1 : PosReal) : ℝ) : EReal) • f) x z)
      hprox_proper hprox_closed hprox_convex ((μ + 1 : PosReal)⁻¹))

/-- a minimizer of the outer penalty remains a minimizer after Moreau
smoothing, because the smoothing infimum is attained at the same point. -/
lemma moreau_envelope_isMinOn_of_isMinOn {G : E → EReal} {ν : PosReal} {u : E}
    (hu : IsMinOn G Set.univ u) :
    IsMinOn (M[ν, G]) Set.univ u := by
  -- Compare the smoothed value at `u` with the outer minimum value `G u`.
  rw [isMinOn_univ_iff] at hu ⊢
  intro y
  have hu_upper : M[ν, G] u ≤ G u := by
    -- Evaluating the infimum at `z = u` gives the upper bound.
    rw [moreau_envelope_apply]
    have hi :
        (⨅ z : E, G z + ((((1 / (2 * ν) : ℝ) * ‖u - z‖ ^ (2 : ℕ)) : ℝ) : EReal)) ≤
          G u + ((((1 / (2 * ν) : ℝ) * ‖u - u‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
      exact iInf_le (fun z : E ↦
        G z + ((((1 / (2 * ν) : ℝ) * ‖u - z‖ ^ (2 : ℕ)) : ℝ) : EReal)) u
    exact le_trans hi (by simp)
  have hu_lower : G u ≤ M[ν, G] y := by
    -- Every integrand is bounded below by the minimal outer value `G u`.
    rw [moreau_envelope_apply]
    refine le_iInf ?_
    intro z
    calc
      G u ≤ G z := hu z
      _ ≤ G z + ((((1 / (2 * ν) : ℝ) * ‖y - z‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
          have hnonneg_real :
              0 ≤ (1 / (2 * (ν : ℝ)) : ℝ) * ‖y - z‖ ^ (2 : ℕ) := by
            have hν : 0 < (ν : ℝ) := ν.2
            positivity
          have hnonneg :
              (0 : EReal) ≤ ((((1 / (2 * ν) : ℝ) * ‖y - z‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
            exact_mod_cast hnonneg_real
          simpa using le_add_of_nonneg_right hnonneg
  exact le_trans hu_upper hu_lower

/-- if a Moreau-envelope minimizer already attains the unique minimum
value of the outer function, then the envelope minimizer is the unique outer minimizer. -/
lemma moreau_minimizer_eq_unique_outer_minimizer_of_value_match
    {G : E → EReal} (hG_proper : IsProperExtendedRealFunction G)
    (hG_closed : LowerSemicontinuous G) (hG_convex : is_convex_function G)
    {ν : PosReal} {u y : E} (hu : IsMinOn G Set.univ u)
    (huniq : ∀ z, IsMinOn G Set.univ z → z = u)
    (hy : IsMinOn (M[ν, G]) Set.univ y) (hvalue : M[ν, G] y = G u) :
    y = u := by
  rcases scaled_function_proper_closed_convex_of_pos G hG_proper hG_closed hG_convex ν with
    ⟨hscaled_proper, hscaled_closed, hscaled_convex⟩
  rcases prox_eq_singleton_of_proper_closed_convex (((ν : ℝ) : EReal) • G)
      hscaled_proper hscaled_closed hscaled_convex y with ⟨w, hwprox⟩
  have hu_univ : ∀ z, G u ≤ G z := by
    simpa [isMinOn_univ_iff] using hu
  let r : ℝ := (1 / (2 * ν) : ℝ) * ‖y - w‖ ^ (2 : ℕ)
  have hmoreau :
      M[ν, G] y = G w + ((r : ℝ) : EReal) := by
    simpa [r] using
      moreau_envelope_eq_of_scaled_prox_eq_singleton (f := G) (μ := ν) (x := y) (u := w) hwprox
  have hr_nonneg_real : 0 ≤ r := by
    have hν : 0 < (ν : ℝ) := ν.2
    positivity
  have hr_nonneg : (0 : EReal) ≤ ((r : ℝ) : EReal) := by
    exact_mod_cast hr_nonneg_real
  have hGw_le_Gu : G w ≤ G u := by
    calc
      G w ≤ G w + ((r : ℝ) : EReal) := by
        simpa using le_add_of_nonneg_right hr_nonneg
      _ = M[ν, G] y := by simpa [r] using hmoreau.symm
      _ = G u := hvalue
  have hGu_le_Gw : G u ≤ G w := hu_univ w
  have hGw_eq_Gu : G w = G u := le_antisymm hGw_le_Gu hGu_le_Gw
  have hw_min : IsMinOn G Set.univ w := by
    rw [isMinOn_univ_iff]
    intro z
    calc
      G w = G u := hGw_eq_Gu
      _ ≤ G z := hu_univ z
  have hw_eq_u : w = u := huniq w hw_min
  have hGu_ne_bot : G u ≠ ⊥ := hG_proper.ne_bot u
  have hGu_ne_top : G u ≠ ⊤ := by
    rcases hG_proper.effective_domain_nonempty with ⟨z, hz⟩
    exact ne_of_lt (lt_of_le_of_lt (hu_univ z) (mem_effective_domain.mp hz))
  have hadd : G u + ((r : ℝ) : EReal) = G u := by
    calc
      G u + ((r : ℝ) : EReal) = G w + ((r : ℝ) : EReal) := by rw [hGw_eq_Gu]
      _ = M[ν, G] y := by simpa [r] using hmoreau.symm
      _ = G u := hvalue
  have htoReal := congrArg EReal.toReal hadd
  rw [EReal.toReal_add hGu_ne_top hGu_ne_bot (EReal.coe_ne_top _) (EReal.coe_ne_bot _),
    EReal.toReal_coe] at htoReal
  have hr_eq_zero : r = 0 := by
    linarith
  have hnorm_sq_eq : ‖y - w‖ ^ (2 : ℕ) = 0 := by
    have hν : 0 < (ν : ℝ) := ν.2
    have hcoeff_pos : 0 < (1 / (2 * (ν : ℝ)) : ℝ) := by
      positivity
    have hmul_zero :
        (1 / (2 * (ν : ℝ)) : ℝ) * ‖y - w‖ ^ (2 : ℕ) = 0 := by
      simpa [r] using hr_eq_zero
    exact (mul_eq_zero.mp hmul_zero).resolve_left hcoeff_pos.ne'
  have hy_eq_w : y = w := by
    have hnorm_eq_zero : ‖y - w‖ = 0 := eq_zero_of_pow_eq_zero hnorm_sq_eq
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_eq_zero)
  exact hy_eq_w.trans hw_eq_u

/-- if the outer penalty has the unique minimizer `u`, then every
minimizer of its Moreau envelope is also `u`. -/
lemma eq_of_isMinOn_moreau_envelope_of_unique_outer_penalty_minimizer
    {x : E} (hf_proper : IsProperExtendedRealFunction f) (hf_closed : LowerSemicontinuous f)
    (hf_convex : is_convex_function f) {ν : PosReal} {u y : E}
    (hu :
      IsMinOn (outer_moreau_penalty (f := f) (μ := μ) x) Set.univ u)
    (huniq :
      ∀ z,
        IsMinOn (outer_moreau_penalty (f := f) (μ := μ) x) Set.univ z → z = u)
    (hy :
      IsMinOn (M[ν, outer_moreau_penalty (f := f) (μ := μ) x]) Set.univ y) :
    y = u := by
  let G : E → EReal := outer_moreau_penalty (f := f) (μ := μ) x
  rcases outer_moreau_penalty_proper_closed_convex (f := f) (μ := μ)
      (x := x) hf_proper hf_closed hf_convex with
    ⟨hG_proper, hG_closed, hG_convex⟩
  have huG : IsMinOn G Set.univ u := by
    simpa [G] using hu
  have huniqG : ∀ z, IsMinOn G Set.univ z → z = u := by
    intro z hz
    exact huniq z (by simpa [G] using hz)
  have hyG : IsMinOn (M[ν, G]) Set.univ y := by
    simpa [G] using hy
  have huG_univ : ∀ z, G u ≤ G z := by
    simpa [isMinOn_univ_iff] using huG
  have hu_moreau : IsMinOn (M[ν, G]) Set.univ u :=
    moreau_envelope_isMinOn_of_isMinOn (ν := ν) huG
  have hu_moreau_univ : ∀ z, M[ν, G] u ≤ M[ν, G] z := by
    simpa [isMinOn_univ_iff] using hu_moreau
  have hy_moreau_univ : ∀ z, M[ν, G] y ≤ M[ν, G] z := by
    simpa [isMinOn_univ_iff] using hyG
  have hu_value : M[ν, G] u = G u := by
    apply le_antisymm
    · -- Evaluating the Moreau infimum at the minimizer itself gives the upper bound.
      rw [moreau_envelope_apply]
      exact le_trans (iInf_le _ u) (by simp)
    · -- Every Moreau integrand is bounded below by the minimum value `G u`.
      rw [moreau_envelope_apply]
      refine le_iInf ?_
      intro z
      calc
        G u ≤ G z := huG_univ z
        _ ≤ G z + ((((1 / (2 * ν) : ℝ) * ‖u - z‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
            have hnonneg_real :
                0 ≤ (1 / (2 * (ν : ℝ)) : ℝ) * ‖u - z‖ ^ (2 : ℕ) := by
              have hν : 0 < (ν : ℝ) := ν.2
              positivity
            have hnonneg :
                (0 : EReal) ≤ ((((1 / (2 * ν) : ℝ) * ‖u - z‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
              exact_mod_cast hnonneg_real
            simpa using le_add_of_nonneg_right hnonneg
  have hvalue : M[ν, G] y = G u := by
    calc
      M[ν, G] y = M[ν, G] u := le_antisymm (hy_moreau_univ u) (hu_moreau_univ y)
      _ = G u := hu_value
  -- The value match forces the Moreau minimizer to collapse to the unique outer minimizer.
  exact
    moreau_minimizer_eq_unique_outer_minimizer_of_value_match
      (G := G) hG_proper hG_closed hG_convex huG huniqG hyG hvalue

/-- applying `lineMap` to the transported point
`x + (μ + 1) • (v - x)` recovers `v`. -/
lemma lineMap_transport_self (x v : E) :
    lineMap x (x + (((μ + 1 : PosReal) : ℝ)) • (v - x))
      (1 / (((μ + 1 : PosReal) : ℝ))) = v := by
  rw [AffineMap.lineMap_apply_module']
  have hmu1_pos : 0 < (((μ + 1 : PosReal) : ℝ)) := by
    simpa using add_pos μ.2 zero_lt_one
  have hmu1 :
      (1 / (((μ + 1 : PosReal) : ℝ))) * (((μ + 1 : PosReal) : ℝ)) = 1 := by
    field_simp [hmu1_pos.ne']
  -- Expanding `lineMap` turns the claim into a scalar cancellation.
  calc
    (1 / (((μ + 1 : PosReal) : ℝ))) • ((x + (((μ + 1 : PosReal) : ℝ)) • (v - x)) - x) + x
        = (1 / (((μ + 1 : PosReal) : ℝ))) • ((((μ + 1 : PosReal) : ℝ)) • (v - x)) + x := by
            module
    _ = (((1 / (((μ + 1 : PosReal) : ℝ))) * (((μ + 1 : PosReal) : ℝ))) • (v - x)) + x := by
          rw [smul_smul]
    _ = v := by
          rw [hmu1, one_smul]
          module

/-- once the scaled proximal point of `f` at `x` is the singleton `{u}`,
the proximal set of the Moreau envelope is the singleton at the transported point
`lineMap x u (1 / (μ + 1))`. -/
theorem prox_moreau_envelope_eq_singleton_of_scaled_prox_eq_singleton_strong
    (hf_proper : IsProperExtendedRealFunction f) (hf_closed : LowerSemicontinuous f)
    (hf_convex : is_convex_function f) {x u : E}
    (hprox : prox[((μ + 1 : ℝ) : EReal) • f] x = {u}) :
    prox[M[μ, f]] x = {lineMap x u (1 / (μ + 1) : ℝ)} := by
  let ν : PosReal :=
    ⟨(μ : ℝ) * (((μ + 1 : PosReal) : ℝ)),
      by
        have hμ : (0 : ℝ) < (μ : ℝ) := μ.2
        have hmu1 : (0 : ℝ) < (((μ + 1 : PosReal) : ℝ)) := by
          simpa using add_pos hμ zero_lt_one
        exact mul_pos hμ hmu1⟩
  let T : E → E := fun z ↦ x + (((μ + 1 : PosReal) : ℝ)) • (z - x)
  let G : E → EReal := outer_moreau_penalty (f := f) (μ := μ) x
  let a : EReal := (((μ + 1 : PosReal) : ℝ) : EReal)
  have ha_nonneg : 0 ≤ a := by
    dsimp [a]
    exact_mod_cast (show 0 ≤ ((μ + 1 : PosReal) : ℝ) by exact le_of_lt (μ + 1).2)
  have ha_bot : a ≠ ⊥ := by
    dsimp [a]
    exact EReal.coe_ne_bot _
  have ha_top : a ≠ ⊤ := by
    dsimp [a]
    exact EReal.coe_ne_top _
  have ha_zero : a ≠ 0 := by
    dsimp [a]
    exact_mod_cast (show (((μ + 1 : PosReal) : ℝ)) ≠ 0 by exact (show 0 < (((μ + 1 : PosReal) : ℝ)) by simpa using add_pos μ.2 zero_lt_one).ne')
  have hu_mem : u ∈ prox[((μ + 1 : ℝ) : EReal) • f] x := by
    rw [hprox]
    simp
  have hu_scaled_univ :
      ∀ z,
        proximal_objective ((((μ + 1 : PosReal) : ℝ) : EReal) • f) x u ≤
          proximal_objective ((((μ + 1 : PosReal) : ℝ) : EReal) • f) x z := by
    rw [mem_proximal_mapping_iff, isMinOn_univ_iff] at hu_mem
    exact hu_mem
  have hu : IsMinOn G Set.univ u := by
    -- The scaled proximal singleton is exactly the unique minimizer of the outer penalty.
    rw [isMinOn_univ_iff]
    intro z
    have hscaled :
        a * G u ≤ a * G z := by
      calc
        a * G u = proximal_objective ((((μ + 1 : PosReal) : ℝ) : EReal) • f) x u := by
          simpa [a, G, Pi.smul_apply, smul_eq_mul] using
            scaled_outer_moreau_penalty_eq_scaled_proximal_objective (f := f) (μ := μ) x u
        _ ≤ proximal_objective ((((μ + 1 : PosReal) : ℝ) : EReal) • f) x z := hu_scaled_univ z
        _ = a * G z := by
          simpa [a, G, Pi.smul_apply, smul_eq_mul] using
            (scaled_outer_moreau_penalty_eq_scaled_proximal_objective (f := f) (μ := μ) x z).symm
    have hdiv := EReal.monotone_div_right_of_nonneg ha_nonneg hscaled
    have hleft : (a * G u) / a = G u := by
      calc
        (a * G u) / a = G u * a / (1 * a) := by rw [mul_comm, one_mul]
        _ = G u / 1 := by rw [EReal.mul_div_mul_cancel ha_bot ha_top ha_zero]
        _ = G u := by simp
    have hright : (a * G z) / a = G z := by
      calc
        (a * G z) / a = G z * a / (1 * a) := by rw [mul_comm, one_mul]
        _ = G z / 1 := by rw [EReal.mul_div_mul_cancel ha_bot ha_top ha_zero]
        _ = G z := by simp
    calc
      G u = (a * G u) / a := hleft.symm
      _ ≤ (a * G z) / a := hdiv
      _ = G z := hright
  have huniq : ∀ z, IsMinOn G Set.univ z → z = u := by
    intro z hz
    have hz_mem : z ∈ prox[((μ + 1 : ℝ) : EReal) • f] x := by
      rw [mem_proximal_mapping_iff, isMinOn_univ_iff]
      intro y
      have hz_univ : ∀ y, G z ≤ G y := by
        simpa [isMinOn_univ_iff] using hz
      calc
        proximal_objective ((((μ + 1 : PosReal) : ℝ) : EReal) • f) x z = a * G z := by
          simpa [a, G, Pi.smul_apply, smul_eq_mul] using
            (scaled_outer_moreau_penalty_eq_scaled_proximal_objective (f := f) (μ := μ) x z).symm
        _ ≤ a * G y := by
          exact mul_le_mul_of_nonneg_left (hz_univ y) ha_nonneg
        _ = proximal_objective ((((μ + 1 : PosReal) : ℝ) : EReal) • f) x y := by
          simpa [a, G, Pi.smul_apply, smul_eq_mul] using
            scaled_outer_moreau_penalty_eq_scaled_proximal_objective (f := f) (μ := μ) x y
    have hz_singleton : z ∈ ({u} : Set E) := by
      rw [hprox] at hz_mem
      simpa using hz_mem
    simpa using hz_singleton
  ext v
  constructor
  · intro hv
    have hv_min : IsMinOn (proximal_objective (M[μ, f]) x) Set.univ v := by
      simpa [mem_proximal_mapping_iff] using hv
    have hv_min_univ : ∀ z, proximal_objective (M[μ, f]) x v ≤ proximal_objective (M[μ, f]) x z := by
      simpa [isMinOn_univ_iff] using hv_min
    have hTv : IsMinOn (M[ν, G]) Set.univ (T v) := by
      rw [isMinOn_univ_iff]
      intro y
      let z : E := lineMap x y (1 / (((μ + 1 : PosReal) : ℝ)))
      -- Route correction: test the proximal objective against the affine inverse image of `y`.
      calc
        M[ν, G] (T v) = proximal_objective (M[μ, f]) x v := by
          symm
          simpa [ν, T, G] using
            proximal_objective_moreau_envelope_eq_outer_moreau_envelope
              (f := f) (μ := μ) x v
        _ ≤ proximal_objective (M[μ, f]) x z := hv_min_univ z
        _ = M[ν, G] (T z) := by
              simpa [ν, T, G] using
                proximal_objective_moreau_envelope_eq_outer_moreau_envelope
                  (f := f) (μ := μ) x z
        _ = M[ν, G] y := by
              rw [moreau_envelope_apply, moreau_envelope_apply]
              have hTz : T z = y := by
                simpa [T, z] using transport_lineMap_eq_of_moreau (μ := μ) x y
              refine iInf_congr fun w ↦ ?_
              rw [hTz]
    have hTv_outer : IsMinOn (M[ν, outer_moreau_penalty (f := f) (μ := μ) x]) Set.univ (T v) := by
      simpa [G] using hTv
    have hTv_eq_u : T v = u := by
      exact
        eq_of_isMinOn_moreau_envelope_of_unique_outer_penalty_minimizer
          (f := f) (μ := μ) hf_proper hf_closed hf_convex
          (by simpa [G] using hu)
          (by
            intro z hz
            exact huniq z (by simpa [G] using hz))
          hTv_outer
    have hv_eq : v = lineMap x u (1 / (((μ + 1 : PosReal) : ℝ))) := by
      have hline :=
        congrArg (fun w : E ↦ lineMap x w (1 / (((μ + 1 : PosReal) : ℝ)))) hTv_eq_u
      calc
        v = lineMap x (T v) (1 / (((μ + 1 : PosReal) : ℝ))) := by
          simpa [T] using (lineMap_transport_self (μ := μ) x v).symm
        _ = lineMap x u (1 / (((μ + 1 : PosReal) : ℝ))) := hline
    simpa [Set.mem_singleton_iff] using hv_eq
  · intro hv
    rw [Set.mem_singleton_iff] at hv
    rw [hv]
    have hu_moreau : IsMinOn (M[ν, G]) Set.univ u :=
      moreau_envelope_isMinOn_of_isMinOn (ν := ν) hu
    have hu_moreau_univ : ∀ y, M[ν, G] u ≤ M[ν, G] y := by
      simpa [isMinOn_univ_iff] using hu_moreau
    rw [mem_proximal_mapping_iff, isMinOn_univ_iff]
    intro z
    calc
      proximal_objective (M[μ, f]) x (lineMap x u (1 / (((μ + 1 : PosReal) : ℝ))))
          = M[ν, G] (T (lineMap x u (1 / (((μ + 1 : PosReal) : ℝ))))) := by
              simpa [ν, T, G] using
                proximal_objective_moreau_envelope_eq_outer_moreau_envelope
                  (f := f) (μ := μ) x (lineMap x u (1 / (((μ + 1 : PosReal) : ℝ))))
      _ = M[ν, G] u := by
            rw [moreau_envelope_apply, moreau_envelope_apply]
            have hTu :
                T (lineMap x u (1 / (((μ + 1 : PosReal) : ℝ)))) = u := by
              simpa [T] using transport_lineMap_eq_of_moreau (μ := μ) x u
            refine iInf_congr fun w ↦ ?_
            rw [hTu]
      _ ≤ M[ν, G] (T z) := hu_moreau_univ (T z)
      _ = proximal_objective (M[μ, f]) x z := by
            symm
            simpa [ν, T, G] using
              proximal_objective_moreau_envelope_eq_outer_moreau_envelope
                (f := f) (μ := μ) x z

-- Proof sketch: apply Theorem 6.3 to the scaled function `((μ + 1 : ℝ) : EReal) • f` to obtain
-- the unique proximal point `u` at `x`; positive scaling preserves properness, closedness, and
-- convexity, and properness excludes `⊥`. Then apply the singleton bridge theorem below to
-- convert that scaled proximal singleton into the singleton formula for `prox[M[μ, f]] x`.
/-- For a proper, lower-semicontinuous, convex extended-real-valued function `f` and
positive parameter `μ`, every point `x` admits a unique proximal point `u` for the
scaled function `(μ + 1) • f`; the proximal set of `M[μ, f]` at `x` is the singleton
containing `lineMap x u (1 / (μ + 1))`. -/
theorem prox_moreau_envelope_eq_singleton_of_proper_closed_convex
    (hf_proper : IsProperExtendedRealFunction f) (hf_closed : LowerSemicontinuous f)
    (hf_convex : is_convex_function f) (x : E) :
    ∃ u : E,
      prox[((μ + 1 : ℝ) : EReal) • f] x = {u} ∧
      prox[M[μ, f]] x = {lineMap x u (1 / (μ + 1) : ℝ)} := by
  -- First extract the unique scaled proximal point promised by Theorem 6.3.
  rcases
      scaled_function_proper_closed_convex_of_pos f hf_proper hf_closed hf_convex (μ + 1) with
    ⟨hscaled_proper, hscaled_closed, hscaled_convex⟩
  rcases
      prox_eq_singleton_of_proper_closed_convex (((μ + 1 : ℝ) : EReal) • f)
        hscaled_proper hscaled_closed hscaled_convex x with
    ⟨u, hprox⟩
  refine ⟨u, hprox, ?_⟩
  -- The repaired bridge theorem transports the singleton scaled proximal set to the prox of the
  -- Moreau envelope by the two-stage minimization identity.
  exact
    prox_moreau_envelope_eq_singleton_of_scaled_prox_eq_singleton_strong
      (f := f) (μ := μ) hf_proper hf_closed hf_convex hprox

end

@[expose] public section

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
variable (f : E → EReal) (μ : PosReal)

-- Proof sketch: expand the proximal objective of `M[μ, f]` at `x` as
-- `v ↦ M[μ, f] v + (1 / 2) ‖v - x‖²`, unfold `M[μ, f]` as an infimum over `y`, and complete the
-- square in `v`. The minimizing `v` for fixed `y` is `lineMap x y (1 / (μ + 1))`, while the
-- remaining outer minimization over `y` is exactly the scaled proximal problem. The hypothesis
-- `hf_ne_bot` excludes the `⊥` pathology, and `hprox` supplies the needed attainment.
/-- If `f` is proper, lower-semicontinuous, and convex and the proximal set of
the scaled function `(μ + 1) • f` at `x` is the singleton `{u}`, then the proximal
set of `M[μ, f]` at `x` is the singleton containing
`lineMap x u (1 / (μ + 1))`, equivalently
`x + (1 / (μ + 1)) • (u - x)`. -/
theorem prox_moreau_envelope_eq_singleton_of_scaled_prox_eq_singleton
    (hf_proper : IsProperExtendedRealFunction f) (hf_closed : LowerSemicontinuous f)
    (hf_convex : is_convex_function f) {x u : E}
    (hprox : prox[((μ + 1 : ℝ) : EReal) • f] x = {u}) :
    prox[M[μ, f]] x = {lineMap x u (1 / (μ + 1) : ℝ)} := by
  -- Reuse the stronger repaired bridge theorem from the proper/closed/convex section above.
  exact
    prox_moreau_envelope_eq_singleton_of_scaled_prox_eq_singleton_strong
      (f := f) (μ := μ) hf_proper hf_closed hf_convex hprox


end

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable (f : E → EReal) (μ : PosReal)

/-- If the scaled function has singleton proximal point `u` at `x`, then `u` lies in the effective domain of `f` and satisfies the corresponding affine support inequality. -/
lemma scaled_prox_singleton_support_of_proper_convex
    (hf_proper : IsProperExtendedRealFunction f) (hf_convex : is_convex_function f) (x u : E)
    (hprox : prox[((μ : EReal) • f)] x = {u}) :
    u ∈ effective_domain f ∧
      ∀ y ∈ effective_domain f,
        ((inner ℝ ((1 / μ : ℝ) • (x - u)) (y - u) : ℝ) : EReal) ≤ f y - f u := by
  let g : E → EReal := ((μ : EReal) • f)
  have hg_proper : IsProperExtendedRealFunction g :=
    scaled_function_proper_of_pos f μ hf_proper
  have hg_convex : is_convex_function g :=
    scaled_function_convex_of_pos f μ hf_proper hf_convex
  rcases prox_singleton_implies_effective_domain_and_inner_support
      g hg_proper hg_convex x u hprox with
    ⟨hu_eff_g, hsupport_g⟩
  have hu_eff : u ∈ effective_domain f :=
    (mem_effective_domain_scaled_function_iff f μ hf_proper u).mp hu_eff_g
  refine ⟨hu_eff, ?_⟩
  intro y hy_eff
  have hy_eff_g : y ∈ effective_domain g :=
    (mem_effective_domain_scaled_function_iff f μ hf_proper y).mpr hy_eff
  have hu_val :
      f u = (((f u).toReal : ℝ) : EReal) :=
    (EReal.coe_toReal (mem_effective_domain.mp hu_eff).ne (hf_proper.ne_bot u)).symm
  have hy_val :
      f y = (((f y).toReal : ℝ) : EReal) :=
    (EReal.coe_toReal (mem_effective_domain.mp hy_eff).ne (hf_proper.ne_bot y)).symm
  have hu_scaled_val :
      g u = ((((μ : ℝ) * (f u).toReal : ℝ)) : EReal) := by
    have htoReal : (g u).toReal = (μ : ℝ) * (f u).toReal := by
      simpa [g] using scaled_function_value_toReal_eq_mul (f := f) (μ := μ) u hu_eff
    calc
      g u = (((g u).toReal : ℝ) : EReal) := by
        rw [EReal.coe_toReal (mem_effective_domain.mp hu_eff_g).ne (hg_proper.ne_bot u)]
      _ = ((((μ : ℝ) * (f u).toReal : ℝ)) : EReal) := by
        exact congrArg (fun r : ℝ ↦ ((r : ℝ) : EReal)) htoReal
  have hy_scaled_val :
      g y = ((((μ : ℝ) * (f y).toReal : ℝ)) : EReal) := by
    have htoReal : (g y).toReal = (μ : ℝ) * (f y).toReal := by
      simpa [g] using scaled_function_value_toReal_eq_mul (f := f) (μ := μ) y hy_eff
    calc
      g y = (((g y).toReal : ℝ) : EReal) := by
        rw [EReal.coe_toReal (mem_effective_domain.mp hy_eff_g).ne (hg_proper.ne_bot y)]
      _ = ((((μ : ℝ) * (f y).toReal : ℝ)) : EReal) := by
        exact congrArg (fun r : ℝ ↦ ((r : ℝ) : EReal)) htoReal
  have hsupport_real :
      inner ℝ (x - u) (y - u) ≤ (μ : ℝ) * ((f y).toReal - (f u).toReal) := by
    have hsupportE := hsupport_g y hy_eff_g
    rw [hu_scaled_val, hy_scaled_val] at hsupportE
    have hsupportE' :
        (((inner ℝ (x - u) (y - u) : ℝ)) : EReal) ≤
          ((((μ : ℝ) * ((f y).toReal - (f u).toReal) : ℝ)) : EReal) := by
      simpa [EReal.coe_sub, mul_sub_left_distrib] using hsupportE
    exact EReal.coe_le_coe_iff.mp hsupportE'
  have hsupport_div :
      inner ℝ ((1 / μ : ℝ) • (x - u)) (y - u) ≤ (f y).toReal - (f u).toReal := by
    have hscaled :
        (1 / μ : ℝ) * inner ℝ (x - u) (y - u) ≤
          (1 / μ : ℝ) * ((μ : ℝ) * ((f y).toReal - (f u).toReal)) := by
      exact
        mul_le_mul_of_nonneg_left hsupport_real
          (by
            simpa [one_div] using
              inv_nonneg.mpr (show 0 ≤ (μ : ℝ) by exact le_of_lt μ.2))
    have hcancel :
        (1 / μ : ℝ) * ((μ : ℝ) * ((f y).toReal - (f u).toReal)) =
          (f y).toReal - (f u).toReal := by
      field_simp [show (μ : ℝ) ≠ 0 by exact_mod_cast μ.2.ne']
    rw [show inner ℝ ((1 / μ : ℝ) • (x - u)) (y - u) =
        (1 / μ : ℝ) * inner ℝ (x - u) (y - u) by
        simpa using inner_smul_left (x - u) (y - u) (1 / μ : ℝ)]
    rw [hcancel] at hscaled
    exact hscaled
  have hsupport_realE :
      (((inner ℝ ((1 / μ : ℝ) • (x - u)) (y - u) : ℝ)) : EReal) ≤
        (((((f y).toReal - (f u).toReal : ℝ)) : EReal)) :=
    EReal.coe_le_coe hsupport_div
  rw [hy_val, hu_val]
  simpa [EReal.coe_sub] using hsupport_realE
/-- Expanding the Moreau quadratic at `u` expresses the penalty as its value at `x`, an affine inner-product term, and a quadratic remainder in `y - x`. -/
lemma quadratic_penalty_expand_at_fixed_point (x y u : E) :
    (1 / (2 * μ : ℝ)) * ‖y - u‖ ^ (2 : ℕ) =
      (1 / (2 * μ : ℝ)) * ‖x - u‖ ^ (2 : ℕ) +
        inner ℝ ((1 / μ : ℝ) • (x - u)) (y - x) +
        (1 / (2 * μ : ℝ)) * ‖y - x‖ ^ (2 : ℕ) := by
  -- Rescale the Chapter 6 quadratic translation identity by the positive parameter `μ`.
  have hbase :
      (1 / (2 : ℝ)) * ‖y - u‖ ^ (2 : ℕ) =
        (1 / (2 : ℝ)) * ‖x - u‖ ^ (2 : ℕ) + inner ℝ (x - u) (y - x) +
          (1 / (2 : ℝ)) * ‖y - x‖ ^ (2 : ℕ) :=
    quadratic_translate_identity u x y
  have hscaled := congrArg (fun t : ℝ => (1 / μ : ℝ) * t) hbase
  simpa [inner_smul_left, mul_add, mul_assoc, mul_left_comm, mul_comm, div_eq_mul_inv] using
    hscaled
/-- The quadratic completion identity rewrites the scaled support term and penalty as a base value, affine increment, and a nonnegative completed square. -/
lemma quadratic_completion_lower_bound (x y u v : E) :
    inner ℝ ((1 / μ : ℝ) • (x - u)) (v - u) +
        (1 / (2 * μ : ℝ)) * ‖y - v‖ ^ (2 : ℕ) =
      (1 / (2 * μ : ℝ)) * ‖x - u‖ ^ (2 : ℕ) +
        inner ℝ ((1 / μ : ℝ) • (x - u)) (y - x) +
        (1 / (2 * μ : ℝ)) * ‖v - (u + (y - x))‖ ^ (2 : ℕ) := by
  -- Translate the residual by `w := v - (u + (y - x))` and expand the square.
  have hvu : v - u = (y - x) + (v - (u + (y - x))) := by
    abel
  have hyv : y - v = (x - u) - (v - (u + (y - x))) := by
    abel
  have hsq :
      ‖y - v‖ ^ (2 : ℕ) =
        ‖x - u‖ ^ (2 : ℕ) - 2 * inner ℝ (x - u) (v - (u + (y - x))) +
          ‖v - (u + (y - x))‖ ^ (2 : ℕ) := by
    rw [hyv, norm_sub_sq_real]
  have hsq_scaled := congrArg (fun t : ℝ => (1 / (2 * μ : ℝ)) * t) hsq
  have hinner :
      inner ℝ ((1 / μ : ℝ) • (x - u)) (v - u) =
        inner ℝ ((1 / μ : ℝ) • (x - u)) (y - x) +
          inner ℝ ((1 / μ : ℝ) • (x - u)) (v - (u + (y - x))) := by
    rw [hvu, inner_add_right]
  have hsmul :
      inner ℝ ((1 / μ : ℝ) • (x - u)) (v - (u + (y - x))) =
        (1 / μ : ℝ) * inner ℝ (x - u) (v - (u + (y - x))) := by
    simpa using inner_smul_left (x - u) (v - (u + (y - x))) (1 / μ : ℝ)
  rw [hinner, hsmul]
  have hcancel :
      (1 / (2 * μ : ℝ)) * (2 * inner ℝ (x - u) (v - (u + (y - x)))) =
        (1 / μ : ℝ) * inner ℝ (x - u) (v - (u + (y - x))) := by
    field_simp [show (μ : ℝ) ≠ 0 by exact_mod_cast μ.2.ne']
  nlinarith [hsq_scaled, hcancel]
/-- An extended-real value bounded between finite real coercions is finite, and its real representative lies between those bounds. -/
lemma finite_ereal_sandwich_toReal_bounds {z : EReal} {a b : ℝ}
    (ha : ((a : ℝ) : EReal) ≤ z) (hb : z ≤ ((b : ℝ) : EReal)) :
    z ≠ ⊥ ∧ z ≠ ⊤ ∧ a ≤ z.toReal ∧ z.toReal ≤ b := by
  -- The finite lower and upper bounds exclude `⊥` and `⊤`, so `toReal` is order-compatible.
  have hz_bot : z ≠ ⊥ := by
    intro hz_bot
    rw [hz_bot] at ha
    exact (not_le_of_gt (EReal.bot_lt_coe a)) ha
  have hz_top : z ≠ ⊤ := by
    intro hz_top
    rw [hz_top] at hb
    exact (not_le_of_gt (EReal.coe_lt_top b)) hb
  have hleft : a ≤ z.toReal := by
    simpa using EReal.toReal_le_toReal ha (EReal.coe_ne_bot a) hz_top
  have hright : z.toReal ≤ b := by
    simpa using EReal.toReal_le_toReal hb hz_bot (EReal.coe_ne_top b)
  exact ⟨hz_bot, hz_top, hleft, hright⟩
/-- At a singleton scaled proximal point, the real Moreau envelope increment after subtracting its affine model lies between zero and the corresponding quadratic bound. -/
lemma moreau_envelope_toReal_remainder_bounds_of_scaled_prox_eq_singleton
    (hf_proper : IsProperExtendedRealFunction f) (hf_convex : is_convex_function f) (x u : E)
    (hprox : prox[((μ : EReal) • f)] x = {u}) :
    let F : E → ℝ := fun y ↦ (M[μ, f] y).toReal
    let g : E := (1 / μ : ℝ) • (x - u)
    ∀ h : E,
      0 ≤ F (x + h) - F x - inner ℝ g h ∧
        F (x + h) - F x - inner ℝ g h ≤ (1 / (2 * μ : ℝ)) * ‖h‖ ^ (2 : ℕ) := by
  -- Build the real remainder bound from the fixed-point `EReal` sandwich around `u`.
  dsimp
  rcases scaled_prox_singleton_support_of_proper_convex
      (f := f) (μ := μ) hf_proper hf_convex x u hprox with
    ⟨hu_eff, hsupport⟩
  have hu_val :
      f u = (((f u).toReal : ℝ) : EReal) :=
    (EReal.coe_toReal (mem_effective_domain.mp hu_eff).ne (hf_proper.ne_bot u)).symm
  have hbase_toReal :
      (M[μ, f] x).toReal =
        (f u).toReal + (1 / (2 * μ : ℝ)) * ‖x - u‖ ^ (2 : ℕ) := by
    -- At the base point, the singleton proximal formula identifies the Moreau value with a
    -- finite affine-quadratic expression.
    have hu_top : f u ≠ ⊤ := (mem_effective_domain.mp hu_eff).ne
    have hu_bot : f u ≠ ⊥ := hf_proper.ne_bot u
    calc
      (M[μ, f] x).toReal =
          (f u + ((((1 / (2 * μ : ℝ)) * ‖x - u‖ ^ (2 : ℕ) : ℝ)) : EReal)).toReal := by
        rw [moreau_envelope_eq_of_scaled_prox_eq_singleton hprox]
      _ = (f u).toReal +
            ((((1 / (2 * μ : ℝ)) * ‖x - u‖ ^ (2 : ℕ) : ℝ) : EReal)).toReal := by
        rw [EReal.toReal_add hu_top hu_bot (EReal.coe_ne_top _) (EReal.coe_ne_bot _)]
      _ = (f u).toReal + (1 / (2 * μ : ℝ)) * ‖x - u‖ ^ (2 : ℕ) := by
        rw [EReal.toReal_coe]
  intro h
  have hlowerE :
      ((((f u).toReal + (1 / (2 * μ : ℝ)) * ‖x - u‖ ^ (2 : ℕ) +
          inner ℝ ((1 / μ : ℝ) • (x - u)) h : ℝ)) : EReal) ≤
        M[μ, f] (x + h) := by
    -- The lower bound comes from the affine support inequality plus nonnegativity of the
    -- completed square in the penalized objective.
    rw [moreau_envelope_apply]
    refine le_iInf ?_
    intro v
    by_cases hv_eff : v ∈ effective_domain f
    · have hv_val :
          f v = (((f v).toReal : ℝ) : EReal) :=
        (EReal.coe_toReal (mem_effective_domain.mp hv_eff).ne (hf_proper.ne_bot v)).symm
      have hsupport_add :
          (((inner ℝ ((1 / μ : ℝ) • (x - u)) (v - u) : ℝ)) : EReal) + f u ≤ f v := by
        exact
          (EReal.le_sub_iff_add_le (.inl (hf_proper.ne_bot u))
            (.inl (mem_effective_domain.mp hu_eff).ne)).1 (hsupport v hv_eff)
      have hquadE :
          ((((inner ℝ ((1 / μ : ℝ) • (x - u)) (v - u) +
              (1 / (2 * μ : ℝ)) * ‖(x + h) - v‖ ^ (2 : ℕ) : ℝ)) : EReal)) =
            ((((1 / (2 * μ : ℝ)) * ‖x - u‖ ^ (2 : ℕ) +
                inner ℝ ((1 / μ : ℝ) • (x - u)) h +
                (1 / (2 * μ : ℝ)) * ‖v - (u + h)‖ ^ (2 : ℕ) : ℝ)) : EReal) := by
        exact
          congrArg (fun r : ℝ ↦ ((r : ℝ) : EReal)) <|
            by
              simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
                (quadratic_completion_lower_bound
                  (μ := μ) x (x + h) u v)
      have hquad_le :
          ((((1 / (2 * μ : ℝ)) * ‖x - u‖ ^ (2 : ℕ) +
              inner ℝ ((1 / μ : ℝ) • (x - u)) h : ℝ)) : EReal) ≤
            ((((inner ℝ ((1 / μ : ℝ) • (x - u)) (v - u) +
                (1 / (2 * μ : ℝ)) * ‖(x + h) - v‖ ^ (2 : ℕ) : ℝ)) : EReal)) := by
        rw [hquadE]
        exact EReal.coe_le_coe <| by
          have hμ_pos : (0 : ℝ) < (μ : ℝ) := μ.2
          have htwoμ_pos : 0 < (2 * μ : ℝ) := by
            nlinarith
          have hcoeff_nonneg : 0 ≤ (1 / (2 * μ : ℝ)) := by
            exact le_of_lt (one_div_pos.mpr htwoμ_pos)
          have hres_nonneg :
              0 ≤ (1 / (2 * μ : ℝ)) * ‖v - (u + h)‖ ^ (2 : ℕ) := by
            exact mul_nonneg hcoeff_nonneg (pow_nonneg (norm_nonneg _) _)
          linarith
      have hstep₁ :
          ((((f u).toReal + (1 / (2 * μ : ℝ)) * ‖x - u‖ ^ (2 : ℕ) +
              inner ℝ ((1 / μ : ℝ) • (x - u)) h : ℝ)) : EReal) ≤
            f u +
              ((((inner ℝ ((1 / μ : ℝ) • (x - u)) (v - u) +
                  (1 / (2 * μ : ℝ)) * ‖(x + h) - v‖ ^ (2 : ℕ) : ℝ)) : EReal)) := by
        rw [hu_val]
        simpa [EReal.coe_add, add_assoc, add_left_comm, add_comm] using
          add_le_add_left hquad_le ((((f u).toReal : ℝ) : EReal))
      have hstep₂ :
          f u +
              ((((inner ℝ ((1 / μ : ℝ) • (x - u)) (v - u) +
                  (1 / (2 * μ : ℝ)) * ‖(x + h) - v‖ ^ (2 : ℕ) : ℝ)) : EReal)) ≤
            f v + ((((1 / (2 * μ : ℝ)) * ‖(x + h) - v‖ ^ (2 : ℕ) : ℝ)) : EReal) := by
        have hsupport_q :=
          add_le_add_right hsupport_add
            ((((1 / (2 * μ : ℝ)) * ‖(x + h) - v‖ ^ (2 : ℕ) : ℝ)) : EReal)
        simpa [EReal.coe_add, add_assoc, add_left_comm, add_comm] using hsupport_q
      exact le_trans hstep₁ hstep₂
    · have hv_top : f v = ⊤ := by
        by_contra hfv_top
        exact hv_eff (mem_effective_domain.mpr (lt_top_iff_ne_top.mpr hfv_top))
      rw [hv_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
  have hupperE :
      M[μ, f] (x + h) ≤
        ((((f u).toReal + (1 / (2 * μ : ℝ)) * ‖x - u‖ ^ (2 : ℕ) +
            inner ℝ ((1 / μ : ℝ) • (x - u)) h +
            (1 / (2 * μ : ℝ)) * ‖h‖ ^ (2 : ℕ) : ℝ)) : EReal) := by
    -- The upper bound comes from evaluating the Moreau infimum at the frozen proximal point `u`.
    calc
      M[μ, f] (x + h) ≤
          f u + ((((1 / (2 * μ : ℝ)) * ‖(x + h) - u‖ ^ (2 : ℕ) : ℝ)) : EReal) := by
        rw [moreau_envelope_apply]
        exact iInf_le _ u
      _ = ((((f u).toReal + (1 / (2 * μ : ℝ)) * ‖x - u‖ ^ (2 : ℕ) +
            inner ℝ ((1 / μ : ℝ) • (x - u)) h +
            (1 / (2 * μ : ℝ)) * ‖h‖ ^ (2 : ℕ) : ℝ)) : EReal) := by
        rw [hu_val]
        exact
          congrArg (fun r : ℝ ↦ ((r : ℝ) : EReal)) <|
            by
              simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
                (quadratic_penalty_expand_at_fixed_point
                  (μ := μ) x (x + h) u)
  rcases finite_ereal_sandwich_toReal_bounds hlowerE hupperE with
    ⟨_, _, hlower, hupper⟩
  have hlower' :
      (M[μ, f] x).toReal + inner ℝ ((1 / μ : ℝ) • (x - u)) h ≤
        (M[μ, f] (x + h)).toReal := by
    rw [hbase_toReal]
    simpa [add_assoc, add_left_comm, add_comm] using hlower
  have hupper' :
      (M[μ, f] (x + h)).toReal ≤
        (M[μ, f] x).toReal + inner ℝ ((1 / μ : ℝ) • (x - u)) h +
          (1 / (2 * μ : ℝ)) * ‖h‖ ^ (2 : ℕ) := by
    rw [hbase_toReal]
    simpa [add_assoc, add_left_comm, add_comm] using hupper
  constructor
  · -- Rearranging the lower affine bound gives nonnegativity of the remainder.
    linarith
  · -- Rearranging the upper affine bound controls the remainder by the quadratic term.
    linarith
/-- A remainder bounded above by a nonnegative quadratic function of the increment is little-o of the identity at the origin. -/
lemma quad_remainder_isLittleO_of_two_sided_bound {R : E → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hR : ∀ h, 0 ≤ R h ∧ R h ≤ c * ‖h‖ ^ (2 : ℕ)) :
    R =o[nhds 0] fun h : E => h := by
  -- First record the quadratic bound as a global `O(‖h‖²)` estimate, then compose with the
  -- standard `‖h‖² = o(h)` asymptotic.
  have hBigO : R =O[nhds 0] fun h : E ↦ ‖h‖ ^ (2 : ℕ) := by
    refine Asymptotics.IsBigO.of_bound c (Filter.Eventually.of_forall ?_)
    intro h
    rcases hR h with ⟨hR_nonneg, hR_le⟩
    simpa [Real.norm_eq_abs, abs_of_nonneg hR_nonneg] using hR_le
  exact hBigO.trans_isLittleO
    (Asymptotics.isLittleO_norm_pow_id (E' := E) (n := 2) (by norm_num))

-- Proof sketch: use the singleton proximal hypothesis to identify `u` as the minimizing point in
-- the Moreau-envelope formula, use `moreau_envelope_eq_real_of_proper_convex` to pass to the
-- real-valued owner `y ↦ (M[μ, f] y).toReal`, and differentiate the quadratic penalty to obtain
-- `(1 / μ) • (x - u)`.
/-- The real-valued Moreau envelope is differentiable at a point with singleton scaled proximal point, with derivative `(1 / μ) • (x - u)`. -/
theorem hasGradientAt_moreau_envelope_toReal_of_scaled_prox_eq_singleton
    (hf_proper : IsProperExtendedRealFunction f) (hf_closed : LowerSemicontinuous f)
    (hf_convex : is_convex_function f) (x u : E)
    (hprox : prox[((μ : EReal) • f)] x = {u}) :
    HasGradientAt (fun y ↦ (M[μ, f] y).toReal) ((1 / μ : ℝ) • (x - u)) x := by
  -- Route correction: the intended proof no longer uses proximal points near `x`.
  -- It should combine:
  -- 1. `scaled_prox_singleton_support_of_proper_convex` for the affine lower support;
  -- 2. `quadratic_penalty_expand_at_fixed_point` for the frozen-point upper model;
  -- 3. `quadratic_completion_lower_bound` to show the remainder is nonnegative; and
  -- 4. `hasGradientAt_iff_isLittleO_nhds_zero` after bounding the remainder by `O(‖h‖²)`.
  -- The new route packages the coercion work into a quadratic remainder lemma before invoking the
  -- standard gradient/little-o characterization.
  rw [hasGradientAt_iff_isLittleO_nhds_zero]
  have hR :
      ∀ h : E,
        0 ≤
            (M[μ, f] (x + h)).toReal - (M[μ, f] x).toReal -
              inner ℝ ((1 / μ : ℝ) • (x - u)) h ∧
          (M[μ, f] (x + h)).toReal - (M[μ, f] x).toReal -
              inner ℝ ((1 / μ : ℝ) • (x - u)) h ≤
            (1 / (2 * μ : ℝ)) * ‖h‖ ^ (2 : ℕ) :=
    moreau_envelope_toReal_remainder_bounds_of_scaled_prox_eq_singleton
      (f := f) (μ := μ) hf_proper hf_convex x u hprox
  exact
    quad_remainder_isLittleO_of_two_sided_bound
      (E := E) (c := (1 / (2 * μ : ℝ)))
      (by
        have hμ_pos : (0 : ℝ) < μ := μ.2
        positivity) hR

-- Proof sketch: apply `HasGradientAt.gradient` to
-- `hasGradientAt_moreau_envelope_toReal_of_scaled_prox_eq_singleton`.
/-- The gradient of the real-valued Moreau envelope at a singleton scaled proximal point is `(1 / μ) • (x - u)`. -/
theorem moreau_envelope_gradient_formula_of_scaled_prox_eq_singleton
    (hf_proper : IsProperExtendedRealFunction f) (hf_closed : LowerSemicontinuous f)
    (hf_convex : is_convex_function f) (x u : E)
    (hprox : prox[((μ : EReal) • f)] x = {u}) :
    ∇ (fun y ↦ (M[μ, f] y).toReal) x = (1 / μ : ℝ) • (x - u) :=
  (hasGradientAt_moreau_envelope_toReal_of_scaled_prox_eq_singleton
    f μ hf_proper hf_closed hf_convex x u hprox).gradient

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

/-- after scaling `f` by `λ`, the `(μ / λ + 1)`-scaled function is
exactly the original function scaled by `μ + λ`. -/
lemma scaled_scaled_function_eq_sum_scale (f : E → EReal) (μ lam : PosReal) :
    (((((μ : ℝ) / (lam : ℝ) + 1 : ℝ) : EReal) • ((lam : EReal) • f)) : E → EReal) =
      ((((μ + lam : ℝ) : EReal) • f) : E → EReal) := by
  ext y
  -- Expand the two pointwise scalar multiplications and compare the real coefficients.
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← EReal.coe_mul]
  congr 1
  field_simp [show (lam : ℝ) ≠ 0 by exact (PosReal.coe_pos lam).ne']

/-- For positive real parameters `μ` and `λ`, the inverse of `μ / λ + 1`
equals the coefficient `λ / (μ + λ)`. -/
lemma moreau_weight_div_eq (μ lam : PosReal) :
    (((μ : ℝ) / (lam : ℝ) + 1 : ℝ))⁻¹ = (lam : ℝ) / (μ + lam : ℝ) := by
  -- Reduce the weight identity to a scalar calculation in `ℝ`.
  field_simp [show (lam : ℝ) ≠ 0 by exact (PosReal.coe_pos lam).ne',
    show (μ + lam : ℝ) ≠ 0 by exact (add_pos (PosReal.coe_pos μ) (PosReal.coe_pos lam)).ne']

/-- scaling the Moreau envelope owner by `λ` rewrites the proximal set
to the proximal set of the correspondingly rescaled Moreau envelope. -/
lemma scaled_moreau_prox_owner_rewrite (f : E → EReal) (μ lam : PosReal) (x : E) :
    prox[(lam : EReal) • M[μ, f]] x = prox[M[μ / lam, (lam : EReal) • f]] x := by
  -- Transport the owner equality from Lemma 6.57 through the proximal-set owner.
  simpa using
    congrArg (fun g : E → EReal ↦ prox[g] x)
      (smul_moreau_envelope_eq_moreau_envelope_scaled_function (E := E) f μ lam)

-- Proof sketch: rewrite `(lam : EReal) • M[μ, f]` as `M[μ / lam, (lam : EReal) • f]` using
-- Lemma 6.57. Apply Theorem 6.63 to the proper closed convex function `(lam : EReal) • f` and the
-- positive parameter `μ / lam`. The resulting scaled proximal singleton is exactly the singleton
-- proximal set of `(((μ + lam : ℝ) : EReal) • f)` at `x`, and the line-map weight simplifies to
-- `lam / (μ + lam)`.
/-- If `f` is a proper closed convex extended-real-valued function and `μ, λ > 0`,
then at every point `x` there is a unique proximal point `u` of the scaled function `(μ + λ) f`,
and the proximal set of the scaled Moreau envelope `λ M[μ, f]` at `x` is the singleton containing
`lineMap x u (λ / (μ + λ))`. Equivalently, the scaled Moreau-envelope proximal point is
`x + (λ / (μ + λ)) (u - x)`. -/
theorem prox_scaled_moreau_envelope_eq_singleton_of_proper_closed_convex
    (f : E → EReal) (μ lam : PosReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f) (x : E) :
    ∃ u : E,
      prox[(((μ + lam : ℝ) : EReal) • f)] x = {u} ∧
      prox[(lam : EReal) • M[μ, f]] x =
        {lineMap x u ((lam : ℝ) / (μ + lam : ℝ))} := by
  let ν : PosReal := μ / lam
  let g : E → EReal := (lam : EReal) • f
  -- First move to the scaled Moreau-envelope problem governed by Theorem 6.63.
  rcases scaled_function_proper_closed_convex_of_pos f hf_proper hf_closed hf_convex lam with
    ⟨hg_proper, hg_closed, hg_convex⟩
  rcases
      prox_moreau_envelope_eq_singleton_of_proper_closed_convex
        (E := E) (f := g) (μ := ν) hg_proper hg_closed hg_convex x with
    ⟨u, hscaled_prox, hscaled_moreau⟩
  have hscaled_owner :
      (((((ν + 1 : PosReal) : ℝ) : EReal) • g) : E → EReal) =
        ((((μ + lam : ℝ) : EReal) • f) : E → EReal) := by
    -- This is the scalar normalization matching Theorem 6.63's input to the corollary's input.
    simpa [ν, g] using scaled_scaled_function_eq_sum_scale (E := E) (f := f) (μ := μ) (lam := lam)
  have hprox :
      prox[(((μ + lam : ℝ) : EReal) • f)] x = {u} := by
    -- Rewrite the scaled proximal singleton produced by Theorem 6.63 to the textbook scale.
    rw [← hscaled_owner]
    exact hscaled_prox
  have howner :
      prox[(lam : EReal) • M[μ, f]] x = prox[M[ν, g]] x := by
    -- Lemma 6.57 provides the owner-level Moreau-envelope scaling identity.
    simpa [ν, g] using scaled_moreau_prox_owner_rewrite (E := E) (f := f) (μ := μ) (lam := lam) x
  refine ⟨u, hprox, ?_⟩
  -- Combine the owner rewrite with Theorem 6.63's singleton formula and simplify the weight.
  rw [howner]
  simpa [ν, g, moreau_weight_div_eq (μ := μ) (lam := lam)] using hscaled_moreau

-- Proof sketch: rewrite the scaled envelope `λ • M[μ, f]` as
-- `M[μ / λ, (lam : EReal) • f]` using Lemma 6.57. Then apply
-- `prox_moreau_envelope_eq_singleton_of_scaled_prox_eq_singleton` with smoothing parameter
-- `μ / lam`. The affine weight `1 / (μ / lam + 1)` simplifies to `lam / (μ + lam)` and the
-- scaled function `(μ / lam + 1) • (lam • f)` simplifies pointwise to `(μ + lam) • f`.
/-- If the proximal set of the scaled function `(μ + λ) f` at `x` is the singleton `{u}`, then
the proximal set of the scaled Moreau envelope `λ M[μ, f]` at `x` is the singleton containing
`lineMap x u (λ / (μ + λ))`, equivalently `x + (λ / (μ + λ)) • (u - x)`. -/
theorem prox_scaled_moreau_envelope_eq_singleton_of_scaled_prox_eq_singleton
    {f : E → EReal} {μ lam : PosReal} (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f) {x u : E}
    (hprox : prox[(((μ + lam : ℝ) : EReal) • f)] x = {u}) :
    prox[(lam : EReal) • M[μ, f]] x =
      {lineMap x u ((lam : ℝ) / (μ + lam : ℝ))} := by
  -- Route correction: this bridge theorem must inherit the proper/closed/convex hypotheses needed
  -- by Theorem 6.63; 
  let ν : PosReal := μ / lam
  let g : E → EReal := (lam : EReal) • f
  rcases scaled_function_proper_closed_convex_of_pos f hf_proper hf_closed hf_convex lam with
    ⟨hg_proper, hg_closed, hg_convex⟩
  have hscaled_owner :
      (((((ν + 1 : PosReal) : ℝ) : EReal) • g) : E → EReal) =
        ((((μ + lam : ℝ) : EReal) • f) : E → EReal) := by
    -- Normalize the scaled function so the hypothesis matches Theorem 6.63 exactly.
    simpa [ν, g] using scaled_scaled_function_eq_sum_scale (E := E) (f := f) (μ := μ) (lam := lam)
  have hscaled_prox :
      prox[((((ν + 1 : PosReal) : ℝ) : EReal) • g)] x = {u} := by
    -- Rewrite the supplied singleton scaled proximal point to the scaled owner used by `g`.
    rw [hscaled_owner]
    exact hprox
  have howner :
      prox[(lam : EReal) • M[μ, f]] x = prox[M[ν, g]] x := by
    -- Lemma 6.57 again handles the owner-level rescaling of the Moreau envelope.
    simpa [ν, g] using scaled_moreau_prox_owner_rewrite (E := E) (f := f) (μ := μ) (lam := lam) x
  rw [howner]
  -- The repaired bridge theorem from Theorem 6.63 now applies verbatim to the scaled function.
  simpa [ν, g, moreau_weight_div_eq (μ := μ) (lam := lam)] using
    prox_moreau_envelope_eq_singleton_of_scaled_prox_eq_singleton
      (E := E) (f := g) (μ := ν) hg_proper hg_closed hg_convex hscaled_prox

end

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

/-- For positive `μ`, the quadratic kernel `y ↦ (1 / (2 * μ)) ‖y‖²` has gradient
`(1 / μ) • x` at `x`. -/
lemma moreau_quadratic_kernel_hasGradientAt (μ : PosReal) (x : E) :
    HasGradientAt (fun y : E ↦ (1 / (2 * μ : ℝ)) * ‖y‖ ^ (2 : ℕ)) ((1 / μ : ℝ) • x) x := by
  -- Differentiate the squared norm, then scale by the Moreau quadratic coefficient.
  have hsq : HasFDerivAt (fun y : E ↦ ‖y‖ ^ (2 : ℕ)) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hscaled :
      HasFDerivAt (fun y : E ↦ (1 / (2 * μ : ℝ)) * ‖y‖ ^ (2 : ℕ))
        ((1 / (2 * μ : ℝ)) • (2 • innerSL ℝ x)) x :=
    hsq.const_mul (1 / (2 * μ : ℝ))
  -- Re-express the Fréchet derivative through the Riesz map to read off the gradient vector.
  have hfrechet :
      ((1 / (2 * μ : ℝ)) • (2 • innerSL ℝ x)) =
        (InnerProductSpace.toDual ℝ E) ((1 / μ : ℝ) • x) := by
    ext y
    have hμ : (μ : ℝ) ≠ 0 := ne_of_gt μ.2
    simp
    field_simp [hμ]
  rw [hfrechet] at hscaled
  simpa using hscaled.hasGradientAt

/-- For positive `μ`, the Moreau quadratic kernel `x ↦ (1 / (2 * μ)) ‖x‖²`
is globally `(1 / μ)`-smooth. -/
lemma moreau_quadratic_kernel_is_inv_mu_smooth (μ : PosReal) :
    is_l_smooth_on (fun y : E ↦ (1 / (2 * μ : ℝ)) * ‖y‖ ^ (2 : ℕ))
      Set.univ (Real.toNNReal (1 / μ)) := by
  rw [is_l_smooth_on_iff_lipschitzOnWith_gradient]
  refine ⟨?_, ?_⟩
  · intro x _
    -- The pointwise gradient formula gives differentiability everywhere.
    exact (moreau_quadratic_kernel_hasGradientAt (E := E) μ x).differentiableAt
  · rw [lipschitzOnWith_iff_norm_sub_le]
    intro x _ y _
    -- The gradient field is the linear map `x ↦ (1 / μ) • x` with Lipschitz bound `1 / μ`.
    have hxgrad :
        ∇ (fun z : E ↦ (1 / (2 * μ : ℝ)) * ‖z‖ ^ (2 : ℕ)) x = (1 / μ : ℝ) • x :=
      (moreau_quadratic_kernel_hasGradientAt (E := E) μ x).gradient
    have hygrad :
        ∇ (fun z : E ↦ (1 / (2 * μ : ℝ)) * ‖z‖ ^ (2 : ℕ)) y = (1 / μ : ℝ) • y :=
      (moreau_quadratic_kernel_hasGradientAt (E := E) μ y).gradient
    rw [hxgrad, hygrad]
    have hμ_nonneg : 0 ≤ (1 / μ : ℝ) := by
      exact le_of_lt (one_div_pos.mpr μ.2)
    calc
      ‖(1 / μ : ℝ) • x - (1 / μ : ℝ) • y‖ = ‖(1 / μ : ℝ) • (x - y)‖ := by
        rw [smul_sub]
      _ = |(1 / μ : ℝ)| * ‖x - y‖ := norm_smul _ _
      _ = max (1 / μ : ℝ) 0 * ‖x - y‖ := by
        rw [abs_of_nonneg hμ_nonneg, max_eq_left hμ_nonneg]
      _ = (↑(Real.toNNReal (1 / μ)) : ℝ) * ‖x - y‖ := by
        rw [Real.coe_toNNReal']
      _ ≤ (↑(Real.toNNReal (1 / μ)) : ℝ) * ‖x - y‖ := le_rfl

/-- On a proper real inner-product space, the real-valued Moreau envelope
`x ↦ (M[μ, f] x).toReal` of a proper lower semicontinuous convex extended-real-valued
function `f` is globally `(1 / μ)`-smooth for each positive `μ`. -/
theorem moreau_envelope_toReal_is_inv_mu_smooth
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f)
    (μ : PosReal) :
    is_l_smooth_on (fun x ↦ (M[μ, f] x).toReal) Set.univ (Real.toNNReal (1 / μ)) := by
  let ωμ : E → ℝ := fun x ↦ (1 / (2 * μ : ℝ)) * ‖x‖ ^ (2 : ℕ)
  have hnorm_sq : ConvexOn ℝ Set.univ (fun x : E ↦ ‖x‖ ^ (2 : ℕ)) :=
    convexOn_univ_norm.pow (fun x _ ↦ norm_nonneg x) 2
  have hcoeff : 0 ≤ 1 / (2 * (μ : ℝ)) := by
    have hμ : 0 < (μ : ℝ) := μ.2
    positivity
  have hω_convex : ConvexOn ℝ Set.univ ωμ := by
    simpa [ωμ] using hnorm_sq.smul hcoeff
  have hω_real : ∀ x, ∃ r : ℝ, (f □ ωμ.toEReal) x = (r : EReal) :=
    moreau_envelope_eq_real_of_proper_convex f μ hf_proper hf_closed hf_convex
  -- Use the defining infimal-convolution equation and the finite dimensionality
  -- of a locally compact real normed space.
  change is_l_smooth_on (fun x ↦ ((f □ ωμ.toEReal) x).toReal) Set.univ (Real.toNNReal (1 / μ))
  exact
    @infimal_convolution_toReal_is_l_smooth E _ _ (FiniteDimensional.of_locallyCompactSpace ℝ)
      f ωμ (Real.toNNReal (1 / μ)) hf_proper hf_closed hf_convex hω_convex
      (moreau_quadratic_kernel_is_inv_mu_smooth (E := E) μ) hω_real

end

end

end

end

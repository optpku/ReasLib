/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import ReasLib.Analysis.Convex.StrongDualSubdifferential

import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Normalized subgradient steps

A continuous-dual subgradient is converted to a vector by the Riesz map and
normalized to give a direction of unit length when the subgradient is nonzero.
The squared-distance identity gives a positive threshold below which steps
from a nonminimizer move strictly closer to a minimizer. The module records
normalized runs and geometric step-size schedules, and bounds the new squared
distance when the subgradient satisfies an angle inequality.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 14.
-/

@[expose] public section

noncomputable section

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The normalized negative subgradient direction `-g / ‖g‖` obtained from a continuous-dual
subgradient via the Fréchet–Riesz map. -/
def normalizedSubgradientDirection (ξ : StrongDual ℝ E) : E :=
  (-((‖ξ‖ : ℝ)⁻¹)) • (InnerProductSpace.toDual ℝ E).symm ξ

/-- Unfolding `normalizedSubgradientDirection ξ` gives the normalized negative Riesz
representative of `ξ`. -/
theorem normalizedSubgradientDirection_eq (ξ : StrongDual ℝ E) :
    normalizedSubgradientDirection ξ =
      (-((‖ξ‖ : ℝ)⁻¹)) • (InnerProductSpace.toDual ℝ E).symm ξ :=
  rfl

/-- The squared distance to `xStar` after a normalized step of size `α` for a dual functional
`gk` of positive norm equals the original squared distance plus the dual-evaluation cross term
and `α ^ 2`. -/
theorem norm_sq_normalized_subgradient_step
    {xk xStar : E} {gk : StrongDual ℝ E}
    (hgk_norm_pos : 0 < ‖gk‖) (α : ℝ) :
    ‖xk + α • normalizedSubgradientDirection gk - xStar‖ ^ 2 =
      ‖xk - xStar‖ ^ 2 + (2 * α / ‖gk‖) * gk (xStar - xk) + α ^ 2 := by
  let vk : E := (InnerProductSpace.toDual ℝ E).symm gk
  have hvk_norm : ‖vk‖ = ‖gk‖ := (InnerProductSpace.toDual ℝ E).symm.norm_map gk
  have h_eval_swap : gk (xk - xStar) = -gk (xStar - xk) := by
    rw [← map_neg, neg_sub]
  -- Express the displacement after the step as a difference to expand its squared norm.
  have hvec :
      xk + α • normalizedSubgradientDirection gk - xStar =
        (xk - xStar) - ((α / ‖gk‖) • vk) := by
    rw [normalizedSubgradientDirection_eq, smul_smul, mul_neg, ← div_eq_mul_inv, neg_smul]
    simp only [vk, sub_eq_add_neg, add_right_comm]
  rw [hvec, norm_sub_sq_real]
  have h_inner :
      inner ℝ (xk - xStar) ((α / ‖gk‖) • vk) = (α / ‖gk‖) * (-gk (xStar - xk)) := by
    rw [real_inner_smul_right, real_inner_comm, ← h_eval_swap]
    exact congrArg ((α / ‖gk‖) * ·) InnerProductSpace.toDual_symm_apply
  have h_norm : ‖(α / ‖gk‖) • vk‖ ^ 2 = α ^ 2 := by
    rw [norm_smul, hvk_norm, Real.norm_eq_abs, abs_div, abs_of_nonneg hgk_norm_pos.le,
      div_mul_cancel₀ _ hgk_norm_pos.ne', sq_abs]
  rw [h_inner, h_norm]
  simp only [div_eq_mul_inv]
  ring

/-- If `gk` evaluates negatively on `xStar - xk`, a normalized step strictly decreases the
squared distance to `xStar` for every stepsize strictly between zero and
`-2 * gk (xStar - xk) / ‖gk‖`. -/
theorem norm_sq_normalized_subgradient_step_lt
    {xk xStar : E} {gk : StrongDual ℝ E} {α Tk : ℝ}
    (h_eval_lt : gk (xStar - xk) < 0)
    (hTk : Tk = -2 * gk (xStar - xk) / ‖gk‖)
    (hα_pos : 0 < α)
    (hα_lt : α < Tk) :
    ‖xk + α • normalizedSubgradientDirection gk - xStar‖ ^ 2 <
      ‖xk - xStar‖ ^ 2 := by
  -- Strict negativity of the evaluation rules out the zero functional.
  have hgk_ne : gk ≠ 0 := by
    intro hgk_zero
    subst hgk_zero
    simp at h_eval_lt
  have hgk_norm_pos : 0 < ‖gk‖ := norm_pos_iff.mpr hgk_ne
  rw [norm_sq_normalized_subgradient_step hgk_norm_pos α]
  have hprod_lt : α * (α - Tk) < 0 :=
    mul_neg_of_pos_of_neg hα_pos (sub_neg.mpr hα_lt)
  have hscalar :
      (2 * α / ‖gk‖) * gk (xStar - xk) + α ^ 2 = α * (α - Tk) := by
    rw [hTk]
    simp only [div_eq_mul_inv]
    ring
  rw [add_assoc, hscalar]
  exact add_lt_of_neg_right _ hprod_lt

/-- For a convex objective `f` on a real Hilbert space, a global minimizer `xStar`, and a
subgradient `gk` at a nonminimizer `xk`, there is a positive threshold such that every
positive step below it along the normalized negative Riesz direction of `gk` strictly
decreases the distance to `xStar`. -/
theorem exists_pos_normalized_subgradient_step_dist_lt
    (f : E → ℝ) (xk xStar : E) (gk : StrongDual ℝ E)
    (_h_convex : ConvexOn ℝ Set.univ f)
    (hxStar : IsMinOn f Set.univ xStar)
    (hxk : ¬ IsMinOn f Set.univ xk)
    (hgk : gk ∈ subdifferentialAt f xk) :
    ∃ Tk : ℝ, 0 < Tk ∧
      ∀ α : ℝ, 0 < α → α < Tk →
        ‖xk + α • normalizedSubgradientDirection gk - xStar‖ < ‖xk - xStar‖ := by
  -- The subgradient hypothesis already supplies the supporting inequality used here.
  have h_eval_lt := subgradient_eval_to_minimizer_lt_zero hxStar hxk hgk
  have hgk_ne : gk ≠ 0 := by
    intro hgk_zero
    subst hgk_zero
    simp at h_eval_lt
  have hgk_norm_pos : 0 < ‖gk‖ := norm_pos_iff.mpr hgk_ne
  let Tk : ℝ := -2 * gk (xStar - xk) / ‖gk‖
  have hTk_pos : 0 < Tk := by
    have hnum_pos : 0 < -2 * gk (xStar - xk) := by linarith
    exact div_pos hnum_pos hgk_norm_pos
  refine ⟨Tk, hTk_pos, ?_⟩
  intro α hα_pos hα_lt
  exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (norm_sq_normalized_subgradient_step_lt h_eval_lt rfl hα_pos hα_lt)

/-- A normalized subgradient run for `f : E → ℝ` starts from an initial
point `x₁`, and for each stage `k ≥ 1` records the iterate `x_k`, a chosen dual subgradient
`g_k ∈ ∂ f(x_k)` of positive norm, and a positive stepsize `α_k`. The update uses the Riesz representative
`(InnerProductSpace.toDual ℝ E).symm g_k`, so the update is
`x_(k + 1) = x_k + α_k • normalizedSubgradientDirection g_k`, i.e.
`x_(k + 1) = x_k - (α_k / ‖g_k‖) • (InnerProductSpace.toDual ℝ E).symm g_k`. -/
structure SubgradientMethod (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] where
  objective : E → ℝ
  initialPoint : E
  iterate : ℕ → E
  subgradient : ℕ → StrongDual ℝ E
  stepSize : ℕ → ℝ
  iterate_one : iterate 1 = initialPoint
  subgradient_mem (k : ℕ) (_ : 1 ≤ k) :
    subgradient k ∈ subdifferentialAt objective (iterate k)
  subgradient_norm_pos (k : ℕ) (_ : 1 ≤ k) :
    0 < ‖subgradient k‖
  stepSize_pos (k : ℕ) (_ : 1 ≤ k) :
    0 < stepSize k
  iterate_succ (k : ℕ) (_ : 1 ≤ k) :
    iterate (k + 1) =
      iterate k + stepSize k • normalizedSubgradientDirection (subgradient k)

namespace SubgradientMethod

/-- The iterate sequence of the run, evaluated at stage `k` to give `x_k`. -/
def iterateValue (method : SubgradientMethod E) : ℕ → E :=
  method.iterate

/-- Evaluating the run at stage `k` returns the stored iterate. -/
theorem iterateValue_eq (method : SubgradientMethod E) (k : ℕ) :
    method.iterateValue k = method.iterate k :=
  rfl

/-- The objective value `f(x_k)` attached to the current iterate. -/
def objectiveValueAt (method : SubgradientMethod E) (k : ℕ) : ℝ :=
  method.objective (method.iterate k)

/-- Unfolding `method.objectiveValueAt k` gives the objective value `f(x_k)`. -/
@[simp] theorem objectiveValueAt_eq
    (method : SubgradientMethod E) (k : ℕ) :
    method.objectiveValueAt k = method.objective (method.iterate k) :=
  rfl

/-- The normalized negative direction computed from the current chosen subgradient `g_k`. -/
def directionAt (method : SubgradientMethod E) (k : ℕ) : E :=
  normalizedSubgradientDirection (method.subgradient k)

/-- Unfolding `method.directionAt k` gives the normalized negative subgradient at stage `k`. -/
theorem directionAt_eq (method : SubgradientMethod E) (k : ℕ) :
    method.directionAt k = normalizedSubgradientDirection (method.subgradient k) :=
  rfl

/-- At every stage `k ≥ 1`, the chosen dual subgradient `g_k` lies in `∂ method.objective(x_k)`.
-/
theorem subgradient_mem_at
    (method : SubgradientMethod E) {k : ℕ} (hk : 1 ≤ k) :
    method.subgradient k ∈ subdifferentialAt method.objective (method.iterate k) :=
  method.subgradient_mem k hk

/-- If `k ≥ 1`, the next iterate is obtained by moving along the normalized negative
subgradient direction by the recorded positive stepsize `α_k`. -/
theorem iterate_succ_eq_add_direction
    (method : SubgradientMethod E) {k : ℕ} (hk : 1 ≤ k) :
    method.iterate (k + 1) = method.iterate k + method.stepSize k • method.directionAt k := by
  simpa [directionAt] using method.iterate_succ k hk


/-- The recorded stepsizes of `method` are geometric with first term `α0` and ratio `q`
when `stepSize (k + 1) = α0 * q ^ k` for every natural `k`. -/
def HasGeometricStepSize (method : SubgradientMethod E) (α0 q : ℝ) : Prop :=
  ∀ k : ℕ, method.stepSize (k + 1) = α0 * q ^ k

/-- A geometric stepsize schedule has stepsize `α0 * q ^ k` at every stage `k + 1`. -/
theorem hasGeometricStepSize_iff
    (method : SubgradientMethod E) (α0 q : ℝ) :
    method.HasGeometricStepSize α0 q ↔
      ∀ k : ℕ, method.stepSize (k + 1) = α0 * q ^ k :=
  Iff.rfl

end SubgradientMethod

/-- The normalized negative direction of a dual subgradient `g` of positive norm has unit norm. -/
lemma normalizedSubgradientDirection_norm_of_norm_pos
    (g : StrongDual ℝ E) (hg : 0 < ‖g‖) :
    ‖normalizedSubgradientDirection g‖ = 1 := by
  -- Expand the direction into the Riesz representative scaled by `-‖g‖⁻¹`.
  rw [normalizedSubgradientDirection_eq, norm_smul]
  simp only [Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg g)), norm_neg,
    LinearIsometryEquiv.norm_map]
  exact inv_mul_cancel₀ (ne_of_gt hg)

/-- Pairing `x - xStar` with the normalized negative Riesz representative of `g` gives
the negative dual evaluation divided by `‖g‖`. -/
private lemma inner_displacement_normalizedSubgradientDirection_eq_neg_div
    (x xStar : E) (g : StrongDual ℝ E) (hg : 0 < ‖g‖) :
    inner ℝ (x - xStar) (normalizedSubgradientDirection g) =
      -(g (x - xStar)) / ‖g‖ := by
  -- Rewrite the direction through the Riesz map and then use symmetry of the real inner product.
  rw [normalizedSubgradientDirection_eq, inner_smul_right, real_inner_comm,
    InnerProductSpace.toDual_symm_apply]
  ring

/-- A step of nonnegative length `α` along the normalized negative direction of `g`
satisfies a squared-distance bound to `xStar` when the dual evaluation on the displacement
is at least `δ₁ * ‖g‖ * ‖x - xStar‖`. -/
lemma sq_dist_after_normalizedSubgradientStep_le
    (x xStar : E) (g : StrongDual ℝ E) (α δ₁ : ℝ)
    (hg : 0 < ‖g‖)
    (hα : 0 ≤ α)
    (hangle : δ₁ * ‖g‖ * ‖x - xStar‖ ≤ g (x - xStar)) :
    ‖x + α • normalizedSubgradientDirection g - xStar‖ ^ 2 ≤
      ‖x - xStar‖ ^ 2 - 2 * δ₁ * α * ‖x - xStar‖ + α ^ 2 := by
  have hdiv : δ₁ * ‖x - xStar‖ ≤ (g (x - xStar)) / ‖g‖ := by
    -- Divide the angle inequality by the positive norm `‖g‖`.
    exact (le_div_iff₀ hg).2
      (by simpa [mul_assoc, mul_left_comm, mul_comm] using hangle)
  have hscaled : 2 * α * (δ₁ * ‖x - xStar‖) ≤
      2 * α * ((g (x - xStar)) / ‖g‖) := by
    -- The coefficient `2 * α` is nonnegative by the stepsize hypothesis.
    gcongr
  have hneg : -(2 * α * ((g (x - xStar)) / ‖g‖)) ≤
      -(2 * α * (δ₁ * ‖x - xStar‖)) := by
    exact neg_le_neg hscaled
  have hmain : -2 * α * (g (x - xStar)) / ‖g‖ ≤
      -2 * δ₁ * α * ‖x - xStar‖ := by
    convert hneg using 1 <;> ring
  calc
    ‖x + α • normalizedSubgradientDirection g - xStar‖ ^ 2
        = ‖(x - xStar) + α • normalizedSubgradientDirection g‖ ^ 2 := by
          congr 1
          abel_nf
    _ = ‖x - xStar‖ ^ 2
          + 2 * inner ℝ (x - xStar) (α • normalizedSubgradientDirection g)
          + ‖α • normalizedSubgradientDirection g‖ ^ 2 := by
          rw [norm_add_sq_real]
    _ = ‖x - xStar‖ ^ 2
          + 2 * α * inner ℝ (x - xStar) (normalizedSubgradientDirection g)
          + ‖α • normalizedSubgradientDirection g‖ ^ 2 := by
          -- Pull the scalar `α` out of the right inner-product slot.
          rw [inner_smul_right]
          ring
    _ = ‖x - xStar‖ ^ 2
          - 2 * α * (g (x - xStar)) / ‖g‖
          + ‖α • normalizedSubgradientDirection g‖ ^ 2 := by
          rw [inner_displacement_normalizedSubgradientDirection_eq_neg_div x xStar g hg]
          ring
    _ ≤ ‖x - xStar‖ ^ 2
          - 2 * δ₁ * α * ‖x - xStar‖
          + ‖α • normalizedSubgradientDirection g‖ ^ 2 := by
          have hstep :
              -2 * α * (g (x - xStar)) / ‖g‖ + ‖α • normalizedSubgradientDirection g‖ ^ 2 ≤
                -2 * δ₁ * α * ‖x - xStar‖ + ‖α • normalizedSubgradientDirection g‖ ^ 2 :=
            by
              simpa [add_comm, add_left_comm, add_assoc] using
                add_le_add_right hmain (‖α • normalizedSubgradientDirection g‖ ^ 2)
          have hstep' := add_le_add_left hstep (‖x - xStar‖ ^ 2)
          convert hstep' using 1 <;> ring
    _ = ‖x - xStar‖ ^ 2 - 2 * δ₁ * α * ‖x - xStar‖ + α ^ 2 := by
          -- The normalized direction has unit norm, so the squared step term is exactly `α ^ 2`.
          rw [norm_smul, normalizedSubgradientDirection_norm_of_norm_pos g hg]
          simp [pow_two, Real.norm_of_nonneg hα]

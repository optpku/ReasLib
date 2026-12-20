/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.Real.Sqrt

/-!
# Square-root regularization of the norm

`smooth_norm_penalty` sends `x` to `√(‖x‖² + β²)`. It dominates the original
norm and is strictly positive when `β > 0`. For positive `β`, it is convex
on the whole real normed space, as follows from the triangle inequality in
the product equipped with the ℓ² norm.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 8.
-/

@[expose] public section

noncomputable section

variable {E : Type*} [NormedAddCommGroup E]

/-- The smooth norm penalty with real parameter `β` sends `x` to `√(‖x‖ ^ 2 + β ^ 2)`. -/
def smooth_norm_penalty (β : ℝ) : E → ℝ :=
  fun x ↦ Real.sqrt (‖x‖ ^ 2 + β ^ 2)

/-- The value of the smooth norm penalty at `x` is `√(‖x‖ ^ 2 + β ^ 2)`. -/
theorem smooth_norm_penalty_apply (β : ℝ) (x : E) :
    smooth_norm_penalty β x = Real.sqrt (‖x‖ ^ 2 + β ^ 2) :=
  rfl

/-- Squaring the smooth norm penalty gives the sum of the squared norm and squared parameter. -/
theorem smooth_norm_penalty_sq
    (β : ℝ) (x : E) :
    (smooth_norm_penalty β x) ^ 2 = ‖x‖ ^ 2 + β ^ 2 := by
  -- Unfold the definition and square the defining square root.
  rw [smooth_norm_penalty_apply, Real.sq_sqrt (by positivity)]

/-- The smooth norm penalty is strictly positive when its parameter is positive. -/
theorem smooth_norm_penalty_pos
    (β : ℝ) (hβ : 0 < β) (x : E) :
    0 < smooth_norm_penalty β x := by
  -- The radicand contains the strictly positive term `β ^ 2`.
  rw [smooth_norm_penalty_apply]
  exact Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hβ))

/-- The smooth norm penalty dominates the norm for every real parameter. -/
theorem norm_le_smooth_norm_penalty
    (β : ℝ) (x : E) :
    ‖x‖ ≤ smooth_norm_penalty β x := by
  -- Compare squares; both sides are nonnegative.
  rw [smooth_norm_penalty_apply]
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1
  rw [Real.sq_sqrt (by positivity)]
  exact le_add_of_nonneg_right (sq_nonneg β)

/-- For `0 < β`, the smooth norm penalty with parameter `β` is convex on the whole real normed
space. -/
theorem convexOn_smooth_norm_penalty [NormedSpace ℝ E] (β : ℝ) (hβ : 0 < β) :
    ConvexOn ℝ (Set.univ : Set E) (smooth_norm_penalty β) := by
  have _ := hβ
  have penalty_eq_norm (x : E) : smooth_norm_penalty β x = ‖WithLp.toLp 2 (x, β)‖ := by
    rw [smooth_norm_penalty_apply, WithLp.prod_norm_eq_of_L2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs]
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have hpair :
      WithLp.toLp 2 (a • x + b • y, β) =
        a • WithLp.toLp 2 (x, β) + b • WithLp.toLp 2 (y, β) := by
    rw [← WithLp.toLp_add, ← WithLp.toLp_smul, ← WithLp.toLp_smul]
    apply congrArg (WithLp.toLp 2)
    change (a • x + b • y, β) = a • (x, β) + b • (y, β)
    refine Prod.ext rfl ?_
    change β = a * β + b * β
    rw [← add_mul, hab, one_mul]
  -- The claim is the norm convexity inequality for the `L²` pair `(x, β)`.
  calc
    smooth_norm_penalty β (a • x + b • y)
      = ‖WithLp.toLp 2 (a • x + b • y, β)‖ := penalty_eq_norm _
    _ = ‖a • WithLp.toLp 2 (x, β) + b • WithLp.toLp 2 (y, β)‖ := by rw [hpair]
    _ ≤ ‖a • WithLp.toLp 2 (x, β)‖ + ‖b • WithLp.toLp 2 (y, β)‖ := norm_add_le _ _
    _ = a * ‖WithLp.toLp 2 (x, β)‖ + b * ‖WithLp.toLp 2 (y, β)‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ = a * smooth_norm_penalty β x + b * smooth_norm_penalty β y := by
          rw [← penalty_eq_norm, ← penalty_eq_norm]

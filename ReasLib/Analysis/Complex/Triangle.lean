/-
Copyright (c) 2026 Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Convex
public import Mathlib.Analysis.Convex.StrictConvexSpace

/-!
# Equality in the complex triangle inequality

For two nonzero complex numbers, the norm of their sum equals the sum of their
norms exactly when they lie on the same ray from the origin. The criterion is
expressed by one number being a positive real multiple of the other.
-/

@[expose] public section

namespace Complex

/-- Two nonzero complex numbers attain equality in the triangle inequality exactly when one
 is a positive real multiple of the other. -/
theorem norm_add_eq_iff_exists_pos_real_mul (z w : ℂ) (hz : z ≠ 0) (hw : w ≠ 0) :
    ‖z + w‖ = ‖z‖ + ‖w‖ ↔ ∃ c : ℝ, 0 < c ∧ z = (c : ℂ) * w := by
  constructor
  · intro hEq
    have hRay : SameRay ℝ z w := sameRay_iff_norm_add.mpr hEq
    rcases hRay.exists_pos_right hz hw with ⟨c, hc, hcw⟩
    refine ⟨c, hc, ?_⟩
    simpa [Algebra.smul_def] using hcw
  · rintro ⟨c, hc, hzw⟩
    have hzw' : z = c • w := by
      simpa [Algebra.smul_def] using hzw
    have hRay : SameRay ℝ z w := by
      rw [hzw']
      exact SameRay.sameRay_pos_smul_left w hc
    exact hRay.norm_add

end Complex

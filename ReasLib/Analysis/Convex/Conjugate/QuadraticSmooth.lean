/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Conjugate.Quadratic
public import ReasLib.Analysis.Convex.Conjugate.Smooth
import ReasLib.Analysis.Normed.Convex

/-!
# Strong convexity of the conjugate of half the squared norm

On a finite-dimensional real normed space, if half the squared norm is
globally `1 / σ`-smooth for `σ > 0`, its Fenchel conjugate is finite and
`σ`-strongly convex on the continuous dual. The dual norm formula gives
finiteness, so the smoothness-to-strong-convexity theorem applies on the
whole dual. The result includes the conjugate estimate for squared
finite-dimensional ℓᵖ norms.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 5.
-/

public section

/-- On a finite-dimensional real normed space, if half the squared norm is globally
`(1 / σ)`-smooth for `σ > 0`, then the real part of its Fenchel conjugate is
`σ`-strongly convex on the entire continuous dual. -/
theorem strongConvexOn_toReal_conjugate_half_norm_sq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {σ : ℝ} (hσ : 0 < σ)
    (hsmooth : is_l_smooth_on (fun x : E ↦ ‖x‖ ^ (2 : ℕ) / 2) Set.univ
      (Real.toNNReal (1 / σ))) :
    StrongConvexOn Set.univ σ (fun η : StrongDual ℝ E ↦
      (conjugate_function_strongDual
        (Function.toEReal (fun x : E ↦ ‖x‖ ^ (2 : ℕ) / 2)) η).toReal) := by
  let f : E → ℝ := fun x ↦ ‖x‖ ^ (2 : ℕ) / 2
  have hdom : effective_domain (conjugate_function_strongDual f.toEReal) = Set.univ := by
    ext η
    constructor
    · intro _
      exact Set.mem_univ η
    · intro _
      apply mem_effective_domain.mpr
      have hconj :
          conjugate_function_strongDual f.toEReal η =
            (((1 / 2 : ℝ) * dualNorm (η : Module.Dual ℝ E) ^ (2 : ℕ) : ℝ) : EReal) := by
        change conjugate_function (fun x : E ↦ ((‖x‖ ^ (2 : ℕ) / 2 : ℝ) : EReal))
          (η : Module.Dual ℝ E) = _
        simpa only [div_eq_mul_inv, one_mul, mul_comm] using
          (half_squared_norm_conjugate_eq_half_dualNorm_sq (η : Module.Dual ℝ E))
      rw [hconj]
      exact EReal.coe_lt_top _
  have hstrong := strongConvexOn_toReal_conjugate_function_of_convex_is_l_smooth
    σ hσ f (half_norm_sq_convexOn_univ (E := E)) hsmooth
  rw [hdom] at hstrong
  exact hstrong

end

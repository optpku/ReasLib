/-
Integration reference: https://github.com/lsernau/grh-lean
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Dot products and the Euclidean norm -/

public section

open scoped ComplexOrder Matrix
open WithLp

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]

namespace EuclideanSpace

theorem star_dot_self_eq_sum (x : ι → 𝕜) :
    star x ⬝ᵥ x = ((∑ i, ‖x i‖ ^ 2 : ℝ) : 𝕜) := by
  simp [dotProduct, RCLike.conj_mul]

theorem star_dot_self_eq_norm_sq (x : ι → 𝕜) :
    star x ⬝ᵥ x = (‖toLp 2 x‖ : 𝕜) ^ 2 := by
  rw [star_dot_self_eq_sum, ← RCLike.ofReal_pow, PiLp.norm_sq_eq_of_L2]

/-- The sup norm of a finite vector is bounded by its Euclidean norm. -/
theorem norm_sq_le_re_star_dot (x : ι → 𝕜) :
    ‖x‖ ^ 2 ≤ RCLike.re (star x ⬝ᵥ x) := by
  rw [star_dot_self_eq_norm_sq, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  exact pow_le_pow_left₀ (norm_nonneg _) (pi_norm_le_iff_of_nonneg (norm_nonneg _)
    |>.mpr fun i => PiLp.norm_apply_le (toLp 2 x) i) _

/-- Coordinates of a matrix form, with the antilinear argument first. -/
theorem star_dot_mulVec_eq_inner [DecidableEq ι] (A : Matrix ι ι 𝕜) (x y : ι → 𝕜) :
    star x ⬝ᵥ A *ᵥ y = inner 𝕜 (toLp 2 x) (A.toEuclideanLin (toLp 2 y)) := by
  rw [inner_eq_star_dotProduct, dotProduct_comm]
  rfl

end EuclideanSpace

end

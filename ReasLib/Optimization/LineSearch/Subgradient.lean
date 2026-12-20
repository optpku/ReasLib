/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Subgradient
public import ReasLib.Optimization.LineSearch.DescentDirection

/-!
# Ascent along a subgradient

For a whole-space subgradient `s` of a real-valued function at `x`, the affine
support bounds the function at `x + t • s` below by its value at `x` plus
`t * (s ⬝ᵥ s)`. Thus a nonzero subgradient is a strict local ascent
direction, and every subgradient is excluded as a strict local descent direction.
-/

public section

open scoped Matrix
open ReasLib.Analysis.Convex
  (is_subgradient_on subgradient_self_ray_lower_bound subgradient_self_ray_ge)

namespace LineSearch

variable {n : ℕ}

/-- A nonzero whole-space subgradient is a strict local ascent direction because
its affine lower support increases along the subgradient direction. -/
theorem isLocalAscentDirection_of_nonzero_subgradient
    (g : (Fin n → ℝ) → ℝ) (x s : Fin n → ℝ)
    (hs : is_subgradient_on g Set.univ x s) (hs_ne : s ≠ 0) :
    IsLocalAscentDirection g x s := by
  refine isLocalAscentDirection_iff.mpr ⟨1, zero_lt_one, ?_⟩
  intro t ht _
  have hdot_nonneg : 0 ≤ s ⬝ᵥ s :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (s i)
  -- The self-dot-product is positive because the subgradient is nonzero.
  have hdot : 0 < s ⬝ᵥ s :=
    lt_of_le_of_ne hdot_nonneg (fun h ↦ hs_ne (dotProduct_self_eq_zero.mp h.symm))
  exact (lt_add_of_pos_right (g x) (mul_pos ht hdot)).trans_le
    (subgradient_self_ray_lower_bound g x s hs t)

/-- A whole-space subgradient cannot be a strict local descent direction at its
base point, even when the subgradient is zero. -/
theorem not_isLocalDescentDirection_of_subgradient
    (g : (Fin n → ℝ) → ℝ) (x s : Fin n → ℝ)
    (hs : is_subgradient_on g Set.univ x s) :
    ¬ IsLocalDescentDirection g x s := by
  intro hdesc
  obtain ⟨ε, hε, hstep⟩ := hdesc.exists_pos
  have ht := half_pos hε
  exact (not_lt_of_ge (subgradient_self_ray_ge g x s hs ht.le))
    (hstep ht (half_lt_self hε))

end LineSearch

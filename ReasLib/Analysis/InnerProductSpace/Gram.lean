/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-! # Quadratic forms and order of Gram matrices -/

public section

namespace Matrix

open scoped ComplexOrder

variable {𝕜 ι E F : Type*} [RCLike 𝕜] [Fintype ι]
  [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [SeminormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- A Gram quadratic form is the squared seminorm of a linear combination. -/
theorem star_dotProduct_gram_mulVec_self (v : ι → E) (x : ι → 𝕜) :
    star x ⬝ᵥ (gram 𝕜 v) *ᵥ x = ((‖∑ i, x i • v i‖ ^ 2 : ℝ) : 𝕜) := by
  rw [star_dotProduct_gram_mulVec, inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow]

/-- The order of Gram matrices compares all linear combinations, even for
families in different spaces and without any independence assumption. -/
theorem posSemidef_gram_sub_gram_iff (u : ι → E) (v : ι → F) :
    (gram 𝕜 v - gram 𝕜 u).PosSemidef ↔
      ∀ x : ι → 𝕜, ‖∑ i, x i • u i‖ ≤ ‖∑ i, x i • v i‖ := by
  rw [posSemidef_iff_dotProduct_mulVec,
    and_iff_right ((isHermitian_gram 𝕜 v).sub (isHermitian_gram 𝕜 u))]
  refine forall_congr' fun x => ?_
  rw [sub_mulVec, dotProduct_sub, sub_nonneg, star_dotProduct_gram_mulVec_self,
    star_dotProduct_gram_mulVec_self, RCLike.ofReal_le_ofReal,
    sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]

/-- An expansive linear map increases the Gram matrix in the positive semidefinite order. -/
theorem posSemidef_gram_map_sub_gram (u : ι → E) (L : E →ₗ[𝕜] F)
    (hL : ∀ z, ‖z‖ ≤ ‖L z‖) : (gram 𝕜 (fun i => L (u i)) - gram 𝕜 u).PosSemidef := by
  refine (posSemidef_gram_sub_gram_iff u _).mpr fun x => ?_
  simpa only [map_sum, map_smul] using hL (∑ i, x i • u i)

end Matrix

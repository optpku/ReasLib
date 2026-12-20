/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Tactic.Abel

/-!
# Bundling bounded linear maps

Turning a function with an `IsBoundedLinearMap` witness into a
`ContinuousLinearMap` preserves its values. Bundling the underlying function
of an existing continuous linear map with its bounded-linearity witness
recovers that map. A continuous linear map that detects a given direction also
bounds the norm of a vector with a bounded residual along that direction.
-/

public section

universe u v w

variable {𝕜 : Type u} {H₁ : Type v} {H₂ : Type w}
variable [NontriviallyNormedField 𝕜]
variable [SeminormedAddCommGroup H₁] [NormedSpace 𝕜 H₁]
variable [SeminormedAddCommGroup H₂] [NormedSpace 𝕜 H₂]

namespace IsBoundedLinearMap

/-- Evaluating the bundled operator associated to `hf` recovers the original map. -/
@[simp] theorem toContinuousLinearMap_apply {f : H₁ → H₂} (hf : IsBoundedLinearMap 𝕜 f)
    (x : H₁) :
    IsBoundedLinearMap.toContinuousLinearMap f hf x = f x :=
  rfl

end IsBoundedLinearMap

namespace ContinuousLinearMap

/-- Bundling the unbundled bounded-linearity witness of `K` recovers `K`. -/
@[simp] theorem toContinuousLinearMap_isBoundedLinearMap (K : H₁ →L[𝕜] H₂) :
    IsBoundedLinearMap.toContinuousLinearMap K K.isBoundedLinearMap = K := by
  ext x
  rfl

/-- If `K` is nonzero on the chosen direction `one` and the residual `f - m • one`
has norm at most `P`, then `P`, the norm of `K f`, and the operator norm of `K`
bound the norm of `f` quantitatively. -/
theorem norm_le_of_norm_sub_smul_le
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (K : X →L[ℝ] Y) (one f : X) (m P : ℝ)
    (hKone : K one ≠ 0) (hcenter : ‖f - m • one‖ ≤ P) :
    ‖f‖ ≤ P + ((‖K f‖ + ‖K‖ * P) / ‖K one‖) * ‖one‖ := by
  have hk : 0 < ‖K one‖ := norm_pos_iff.2 hKone
  have hKm : |m| * ‖K one‖ ≤ ‖K f‖ + ‖K‖ * P := by
    calc
      _ = ‖K (m • one)‖ := by rw [map_smul, norm_smul, Real.norm_eq_abs]
      _ = ‖K f - K (f - m • one)‖ := by rw [map_sub]; congr 1; abel
      _ ≤ ‖K f‖ + ‖K (f - m • one)‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add_right ((K.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hcenter (norm_nonneg K))) _
  have hm : |m| ≤ (‖K f‖ + ‖K‖ * P) / ‖K one‖ := (le_div_iff₀ hk).2 hKm
  calc
    ‖f‖ = ‖(f - m • one) + m • one‖ := by congr 1; abel
    _ ≤ ‖f - m • one‖ + ‖m • one‖ := norm_add_le _ _
    _ = ‖f - m • one‖ + |m| * ‖one‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ _ := add_le_add hcenter (mul_le_mul_of_nonneg_right hm (norm_nonneg _))

end ContinuousLinearMap

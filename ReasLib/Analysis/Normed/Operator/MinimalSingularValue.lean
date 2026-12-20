/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Normed.Module.RCLike.Basic

/-!
# Least singular value of a continuous linear map

The least singular value is the infimum of `‖A x‖ / ‖x‖` over nonzero vectors.
It gives a lower bound on norm expansion and is supermultiplicative under
composition. For a continuous linear equivalence it is the reciprocal of the
operator norm of the inverse. Over the real or complex scalars, the infimum can
also be taken over the image norms of unit vectors.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*,
  Chapter 4.
-/

public noncomputable section

universe u v w

variable {𝕜 : Type w} {E₁ : Type u} {E₂ : Type v}

section NormedField

variable [NormedField 𝕜]
  [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
  [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]

/-- The least singular value of a continuous linear map `A` is the infimum of the
quotients `‖A x‖ / ‖x‖` over nonzero vectors `x`. -/
@[expose] def ContinuousLinearMap.minimalSingularValue (A : E₁ →L[𝕜] E₂) : ℝ :=
  sInf (Set.range fun x : {x : E₁ // x ≠ 0} ↦ ‖A x.1‖ / ‖x.1‖)

/-- The least singular value of a continuous linear equivalence is the least singular
value of its underlying continuous linear map. -/
abbrev ContinuousLinearEquiv.minimalSingularValue (A : E₁ ≃L[𝕜] E₂) : ℝ :=
  ContinuousLinearMap.minimalSingularValue (A : E₁ →L[𝕜] E₂)

/-- The least singular value of `A` equals the infimum of `‖A x‖ / ‖x‖` over nonzero
vectors `x`. -/
theorem minimalSingularValue_def (A : E₁ →L[𝕜] E₂) :
    A.minimalSingularValue =
      sInf (Set.range fun x : {x : E₁ // x ≠ 0} ↦ ‖A x.1‖ / ‖x.1‖) := by
  rfl

/-- The least singular value of a continuous linear map is nonnegative. -/
theorem minimalSingularValue_nonneg (A : E₁ →L[𝕜] E₂) :
    0 ≤ A.minimalSingularValue := by
  rw [minimalSingularValue_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨x, rfl⟩
  exact div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- If the domain is subsingleton, then the least singular value is zero. -/
theorem minimalSingularValue_eq_zero [Subsingleton E₁] (A : E₁ →L[𝕜] E₂) :
    A.minimalSingularValue = 0 := by
  rw [minimalSingularValue_def]
  have hrange :
      Set.range (fun x : {x : E₁ // x ≠ 0} ↦ ‖A x.1‖ / ‖x.1‖) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro y hy
    rcases hy with ⟨x, rfl⟩
    exact x.2 <| Subsingleton.elim _ _
  rw [hrange, Real.sInf_empty]

/-- For every vector `x`, the least singular value of a continuous linear map `A`
times `‖x‖` is a lower bound for `‖A x‖`. -/
theorem ContinuousLinearMap.minimalSingularValue_mul_norm_le
    (A : E₁ →L[𝕜] E₂) (x : E₁) :
    A.minimalSingularValue * ‖x‖ ≤ ‖A x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  · have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hσx : A.minimalSingularValue ≤ ‖A x‖ / ‖x‖ := by
      rw [minimalSingularValue_def]
      refine csInf_le ?_ ?_
      · refine ⟨0, ?_⟩
        rintro y ⟨v, rfl⟩
        exact div_nonneg (norm_nonneg _) (norm_nonneg _)
      · exact ⟨⟨x, hx⟩, rfl⟩
    exact (le_div_iff₀ hxnorm).1 hσx

/-- The least singular value of the composition of two continuous linear maps is at least
the product of their least singular values. -/
theorem ContinuousLinearMap.mul_minimalSingularValue_le_comp.{u₀, u₁, u₂, u₃}
    {𝕜 : Type u₃} {E₀ : Type u₀} {E₁ : Type u₁} {E₂ : Type u₂}
    [NormedField 𝕜]
    [NormedAddCommGroup E₀] [NormedSpace 𝕜 E₀]
    [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
    [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
    (A₁ : E₁ →L[𝕜] E₂) (A₂ : E₀ →L[𝕜] E₁) :
    A₁.minimalSingularValue * A₂.minimalSingularValue ≤ (A₁.comp A₂).minimalSingularValue := by
  by_cases hE₀ : Subsingleton E₀
  · rw [@minimalSingularValue_eq_zero 𝕜 E₀ E₂ _ _ _ _ _ hE₀ (A₁.comp A₂),
      @minimalSingularValue_eq_zero 𝕜 E₀ E₁ _ _ _ _ _ hE₀ A₂, mul_zero]
  · rw [minimalSingularValue_def (A₁.comp A₂)]
    refine le_csInf ?_ ?_
    · obtain ⟨x, hx⟩ := @exists_ne E₀ (not_subsingleton_iff_nontrivial.mp hE₀) 0
      exact ⟨_, ⟨⟨x, hx⟩, rfl⟩⟩
    · rintro _ ⟨x, rfl⟩
      apply (le_div_iff₀ (norm_pos_iff.mpr x.2)).2
      rw [ContinuousLinearMap.comp_apply]
      calc
        (A₁.minimalSingularValue * A₂.minimalSingularValue) * ‖x.1‖ =
            A₁.minimalSingularValue * (A₂.minimalSingularValue * ‖x.1‖) := mul_assoc _ _ _
        _ ≤ A₁.minimalSingularValue * ‖A₂ x.1‖ :=
          mul_le_mul_of_nonneg_left (A₂.minimalSingularValue_mul_norm_le x.1)
            (minimalSingularValue_nonneg A₁)
        _ ≤ ‖A₁ (A₂ x.1)‖ := A₁.minimalSingularValue_mul_norm_le (A₂ x.1)

end NormedField

namespace ContinuousLinearEquiv

variable [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
  [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]

/-- The least singular value of a continuous linear equivalence is the reciprocal
of the operator norm of its inverse. -/
theorem minimalSingularValue_eq_inv_norm_symm (A : E₁ ≃L[𝕜] E₂) :
    A.minimalSingularValue = 1 / ‖A.symm.toContinuousLinearMap‖ := by
  let B := A.symm.toContinuousLinearMap
  change A.minimalSingularValue = 1 / ‖B‖
  by_cases h : ∃ x : E₁, x ≠ 0
  · obtain ⟨x, hx⟩ := h
    have hB_ne : B ≠ 0 := by
      intro hB
      apply hx
      calc
        x = B (A x) := (A.symm_apply_apply x).symm
        _ = 0 := by rw [hB, zero_apply]
    have hB_pos : 0 < ‖B‖ := norm_pos_iff.mpr hB_ne
    have hlower : 1 / ‖B‖ ≤ A.minimalSingularValue := by
      change 1 / ‖B‖ ≤ A.toContinuousLinearMap.minimalSingularValue
      rw [minimalSingularValue_def]
      refine le_csInf ⟨_, ⟨⟨x, hx⟩, rfl⟩⟩ ?_
      rintro _ ⟨z, rfl⟩
      have hzbound : ‖z.1‖ ≤ ‖B‖ * ‖A z.1‖ := by
        simpa [B] using B.le_opNorm (A z.1)
      apply (le_div_iff₀ (norm_pos_iff.mpr z.2)).2
      rw [one_div_mul_eq_div]
      exact (div_le_iff₀ hB_pos).2 (by rwa [mul_comm])
    have hσ_pos : 0 < A.minimalSingularValue :=
      lt_of_lt_of_le (one_div_pos.mpr hB_pos) hlower
    have hnorm_bound : ‖B‖ ≤ 1 / A.minimalSingularValue := by
      refine B.opNorm_le_bound (one_div_pos.mpr hσ_pos).le fun y ↦ ?_
      have hy : A.minimalSingularValue * ‖B y‖ ≤ ‖y‖ := by
        simpa [B] using A.toContinuousLinearMap.minimalSingularValue_mul_norm_le (A.symm y)
      rw [one_div_mul_eq_div]
      exact (le_div_iff₀ hσ_pos).2 (by rwa [mul_comm])
    exact le_antisymm ((le_one_div hB_pos hσ_pos).1 hnorm_bound) hlower
  · have hzero (x : E₁) : x = 0 := not_ne_iff.mp (fun hx ↦ h ⟨x, hx⟩)
    have hB : B = 0 := by
      ext y
      exact hzero (B y)
    have hrange :
        Set.range (fun x : {x : E₁ // x ≠ 0} ↦ ‖A.toContinuousLinearMap x.1‖ / ‖x.1‖) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨x, rfl⟩
      exact x.2 (hzero x.1)
    change A.toContinuousLinearMap.minimalSingularValue = 1 / ‖B‖
    rw [minimalSingularValue_def, hrange, Real.sInf_empty, hB, norm_zero, div_zero]

end ContinuousLinearEquiv

namespace ContinuousLinearMap

variable [RCLike 𝕜]
  [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
  [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]

/-- Scaling a nonzero vector by the reciprocal of its norm puts it on the unit sphere. -/
private theorem normalize_mem_unitSphere (x : {x : E₁ // x ≠ 0}) :
    ((‖x.1‖⁻¹ : 𝕜) • x.1) ∈ Metric.sphere (0 : E₁) 1 :=
  mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := 𝕜) x.2)

/-- The norm of the image of a normalized vector equals the norm quotient at the original
nonzero vector. -/
private theorem norm_image_div_eq_norm_image_normalize
    (A : E₁ →L[𝕜] E₂) (x : {x : E₁ // x ≠ 0}) :
    ‖A x.1‖ / ‖x.1‖ = ‖A ((‖x.1‖⁻¹ : 𝕜) • x.1)‖ := by
  rw [A.map_smul, norm_smul, norm_inv, RCLike.norm_coe_norm, div_eq_mul_inv, mul_comm]

/-- Over an `RCLike` field, the quotients `‖A x‖ / ‖x‖` for nonzero vectors `x`
take exactly the values of `‖A x‖` on the unit sphere. -/
theorem minimalSingularValue_ratioRange_eq_unitSphereNormRange (A : E₁ →L[𝕜] E₂) :
    Set.range (fun x : {x : E₁ // x ≠ 0} ↦ ‖A x.1‖ / ‖x.1‖) =
      Set.range (fun x : Metric.sphere (0 : E₁) 1 ↦ ‖A x.1‖) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨⟨((‖x.1‖⁻¹ : 𝕜) • x.1), normalize_mem_unitSphere x⟩, ?_⟩
    exact (norm_image_div_eq_norm_image_normalize A x).symm
  · rintro ⟨x, rfl⟩
    have hxnorm : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
    have hx : x.1 ≠ 0 := by
      intro hx
      simp [hx] at hxnorm
    refine ⟨⟨x.1, hx⟩, ?_⟩
    change ‖A x.1‖ / ‖x.1‖ = ‖A x.1‖
    rw [hxnorm, div_one]

/-- A continuous linear map `A` over an `RCLike` field has least singular value equal
to the infimum of `‖A x‖` over the unit sphere, in any dimension. -/
theorem minimalSingularValue_eq_sInf_norm_image_unitSphere
    (A : E₁ →L[𝕜] E₂) :
    A.minimalSingularValue =
      sInf (Set.range fun x : Metric.sphere (0 : E₁) 1 ↦ ‖A x.1‖) := by
  rw [minimalSingularValue_def, minimalSingularValue_ratioRange_eq_unitSphereNormRange]

end ContinuousLinearMap

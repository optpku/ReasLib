/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

universe u v

namespace LinearMap

section

variable {E : Type u} {V : Type v}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The canonical operator norm on `E →ₗ[ℝ] V`, induced from the associated continuous linear map
when the domain `E` is finite-dimensional. -/
instance instNormFiniteDimensional : Norm (E →ₗ[ℝ] V) where
  norm A := ‖A.toContinuousLinearMap‖

/-- On a finite-dimensional real normed space, the norm of a linear map is the operator norm of
its associated continuous linear map. -/
theorem norm_def (A : E →ₗ[ℝ] V) : ‖A‖ = ‖A.toContinuousLinearMap‖ :=
  rfl

/-- The operator norm of the continuous linear map associated to a linear map on a
finite-dimensional real normed space equals the norm of the linear map. -/
@[simp] theorem toContinuousLinearMap_norm (A : E →ₗ[ℝ] V) :
    ‖A.toContinuousLinearMap‖ = ‖A‖ :=
  rfl

/-- The operator norm of a linear map from a finite-dimensional real normed space is the
greatest norm of its values on the closed unit ball. -/
theorem norm_isGreatest_on_closedBall (A : E →ₗ[ℝ] V) :
    IsGreatest ((fun x : E ↦ ‖A x‖) '' Metric.closedBall (0 : E) 1) ‖A‖ := by
  let f : E → ℝ := fun y ↦ ‖A y‖
  have hcompact : IsCompact (Metric.closedBall (0 : E) 1) := isCompact_closedBall (0 : E) 1
  have hnonempty : (Metric.closedBall (0 : E) 1).Nonempty :=
    Metric.nonempty_closedBall.2 zero_le_one
  have hcont : ContinuousOn f (Metric.closedBall (0 : E) 1) := by
    have hAcont : Continuous f := by
      let g : E →L[ℝ] V := A.toContinuousLinearMap
      simpa [f, g] using g.continuous.norm
    exact hAcont.continuousOn
  obtain ⟨x, hx_mem, hx_max⟩ := hcompact.exists_isMaxOn hnonempty hcont
  have hnorm_le : ‖A‖ ≤ ‖A x‖ := by
    change ‖A.toContinuousLinearMap‖ ≤ ‖A x‖
    refine (ContinuousLinearMap.opNorm_le_iff (norm_nonneg (A x))).2 ?_
    intro y
    by_cases hy : y = 0
    · simp [hy]
    · have hy_mem : ‖‖y‖⁻¹ • y‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
      have hscaled : ‖A (‖y‖⁻¹ • y)‖ ≤ ‖A x‖ := hx_max (mem_closedBall_zero_iff.mpr hy_mem)
      have hy_decomp : ‖y‖ • (‖y‖⁻¹ • y) = y := by
        rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy), one_smul]
      calc
        ‖A y‖ = ‖A (‖y‖ • (‖y‖⁻¹ • y))‖ := by rw [hy_decomp]
        _ = ‖‖y‖ • A (‖y‖⁻¹ • y)‖ := by rw [map_smul]
        _ = ‖y‖ * ‖A (‖y‖⁻¹ • y)‖ := by
          rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
        _ ≤ ‖y‖ * ‖A x‖ := mul_le_mul_of_nonneg_left hscaled (norm_nonneg _)
        _ = ‖A x‖ * ‖y‖ := by ring
  have hx_le_norm : ‖A x‖ ≤ ‖A‖ := by
    simpa using A.toContinuousLinearMap.unit_le_opNorm x (mem_closedBall_zero_iff.mp hx_mem)
  refine ⟨⟨x, hx_mem, le_antisymm hx_le_norm hnorm_le⟩, ?_⟩
  · rintro _ ⟨y, hy_mem, rfl⟩
    simpa using A.toContinuousLinearMap.unit_le_opNorm y (mem_closedBall_zero_iff.mp hy_mem)

/-- A linear map from a finite-dimensional real normed space attains its operator norm at
a vector in the closed unit ball. -/
theorem exists_norm_le_one_eq_norm (A : E →ₗ[ℝ] V) :
    ∃ x : E, ‖x‖ ≤ 1 ∧ ‖A‖ = ‖A x‖ := by
  rcases (norm_isGreatest_on_closedBall A).1 with ⟨x, hx_mem, hxA⟩
  exact ⟨x, mem_closedBall_zero_iff.mp hx_mem, hxA.symm⟩


end

/-- A linear map from a finite-dimensional normed space over a complete nontrivially normed
field is continuous and has a strictly positive bound on the norm of every image. -/
theorem exists_pos_bound_and_continuous {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (T : E →ₗ[𝕜] F) :
    ∃ M > 0, (∀ x : E, ‖T x‖ ≤ M * ‖x‖) ∧ Continuous (fun x : E => T x) := by
  have hT : Continuous T := T.continuous_of_finiteDimensional
  obtain ⟨M, hM, hbound⟩ := SemilinearMapClass.bound_of_continuous T hT
  exact ⟨M, hM, hbound, hT⟩

end LinearMap

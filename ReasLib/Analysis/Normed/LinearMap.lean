/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen, Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long, Wanli Ma
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Operator.NNNorm
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.Ring

/-!
# Operator norms and continuity of linear maps

A linear map with finite-dimensional real domain inherits the operator norm of
its corresponding continuous linear map. The module proves norm attainment on
the closed unit ball and on the unit sphere when the domain is nontrivial. For
linear maps between normed spaces, continuity at a single point is equivalent
to a global Lipschitz bound. It also bounds the norm of a map applied to a
vector, normalized by the product of their norms, between zero and one.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 1.
* Terence Tao, *Analysis II*, Section 6.1.
* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone
  Operator Theory in Hilbert Spaces*, Chapter 2.
* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*,
  Chapter 6.
* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear
  Programming*, Chapter 5.
-/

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
field is continuous and admits a strictly positive bound on the norm of every image. -/
theorem exists_pos_bound_and_continuous {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (T : E →ₗ[𝕜] F) :
    ∃ M > 0, (∀ x : E, ‖T x‖ ≤ M * ‖x‖) ∧ Continuous (fun x : E => T x) := by
  have hT : Continuous T := T.continuous_of_finiteDimensional
  obtain ⟨M, hM, hbound⟩ := SemilinearMapClass.bound_of_continuous T hT
  exact ⟨M, hM, hbound, hT⟩

section

variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
variable [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
variable [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]

private lemma continuousAt_zero_of_exists_continuousAt
    (T : X →ₗ[𝕜] Y) (hT : ∃ x₀ : X, ContinuousAt T x₀) : ContinuousAt T 0 := by
  rcases hT with ⟨x₀, hx₀⟩
  have hshift : ContinuousAt (fun z : X ↦ T (x₀ + z) - T x₀) 0 := by
    have hTx₀ : ContinuousAt T (x₀ + 0) := by
      simpa using hx₀
    exact (hTx₀.comp <| continuousAt_const.add continuousAt_id).sub continuousAt_const
  simpa [LinearMap.map_add] using hshift

/-- A linear map between seminormed spaces over a nontrivially normed field is continuous if and
only if it is globally Lipschitz. -/
theorem continuous_iff_exists_lipschitzWith (T : X →ₗ[𝕜] Y) :
    Continuous T ↔ ∃ K : NNReal, LipschitzWith K T := by
  constructor
  · intro hT
    obtain ⟨K, _, hK⟩ := SemilinearMapClass.nnbound_of_continuous T hT
    exact ⟨K, AddMonoidHomClass.lipschitz_of_bound_nnnorm T K hK⟩
  · rintro ⟨K, hK⟩
    exact hK.continuous

/-- A linear map between seminormed spaces over a nontrivially normed field is continuous at
some point if and only if it is globally Lipschitz. -/
theorem exists_continuousAt_iff_exists_lipschitzWith (T : X →ₗ[𝕜] Y) :
    (∃ x₀ : X, ContinuousAt T x₀) ↔ ∃ K : NNReal, LipschitzWith K T := by
  constructor
  · intro hT
    exact (continuous_iff_exists_lipschitzWith T).mp <|
      continuous_of_continuousAt_zero T <| continuousAt_zero_of_exists_continuousAt T hT
  · intro hT
    exact ⟨0, (continuous_iff_exists_lipschitzWith T).mpr hT |>.continuousAt⟩

/-- A linear map between seminormed spaces over a nontrivially normed field is continuous at
some point if and only if a nonnegative real constant times the norm of each input difference
bounds the norm of the corresponding output difference. -/
theorem exists_continuousAt_iff_exists_norm_sub_le (T : X →ₗ[𝕜] Y) :
    (∃ x₀ : X, ContinuousAt T x₀) ↔
      ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : X, ‖T x - T y‖ ≤ L * ‖x - y‖ := by
  rw [exists_continuousAt_iff_exists_lipschitzWith]
  constructor
  · rintro ⟨K, hK⟩
    refine ⟨K, K.2, ?_⟩
    intro x y
    simpa [dist_eq_norm] using hK.dist_le_mul x y
  · rintro ⟨L, hL, hT⟩
    refine ⟨Real.toNNReal L, ?_⟩
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simpa [dist_eq_norm, Real.toNNReal_of_nonneg hL] using hT x y

end

end LinearMap

namespace ContinuousLinearMap

section

variable {E : Type u} {F : Type v}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The normalized operator-apply ratio for a continuous linear map always belongs to `[0, 1]`. -/
theorem norm_apply_div_norm_mul_norm_mem_Icc
    (A : E →L[ℝ] F) (u : E) :
    ‖A u‖ / (‖A‖ * ‖u‖) ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hden : ‖A‖ * ‖u‖ = 0
  · -- If the denominator vanishes, either `A = 0` or `u = 0`, so the ratio is exactly `0`.
    rcases mul_eq_zero.mp hden with hA | hu
    · have hA0 : A = 0 := norm_eq_zero.mp hA
      subst hA0
      simp
    · have hu0 : u = 0 := norm_eq_zero.mp hu
      subst hu0
      simp
  · -- Otherwise use the operator norm estimate and divide through by the positive denominator.
    have hden_nonneg : 0 ≤ ‖A‖ * ‖u‖ := mul_nonneg (norm_nonneg A) (norm_nonneg u)
    have hden_pos : 0 < ‖A‖ * ‖u‖ := lt_of_le_of_ne hden_nonneg (Ne.symm hden)
    constructor
    · exact div_nonneg (norm_nonneg (A u)) hden_nonneg
    · exact (div_le_one₀ hden_pos).2 (A.le_opNorm u)

end

/-- A continuous real-linear map into a real seminormed space attains its operator norm on the
unit sphere of its finite-dimensional, nontrivial real normed domain. -/
theorem exists_norm_eq_on_unitSphere {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (A : E →L[ℝ] F) :
    ∃ h ∈ Metric.sphere (0 : E) 1, ‖A‖ = ‖A h‖ := by
  have hcont : ContinuousOn (fun h : E ↦ ‖A h‖) (Metric.sphere (0 : E) 1) :=
    A.continuous.norm.continuousOn
  obtain ⟨h, hh, hsSup⟩ := (isCompact_sphere (0 : E) 1).exists_sSup_image_eq
    (NormedSpace.sphere_nonempty.mpr zero_le_one) hcont
  exact ⟨h, hh, A.sSup_sphere_eq_norm.symm.trans hsSup⟩

end ContinuousLinearMap

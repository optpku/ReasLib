/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Operator.Bilinear
public import ReasLib.Analysis.Normed.Dual
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.Analysis.Normed.Operator.NNNorm

/-!
# Bilinear operator norms and transposes

For a continuous linear map into a strong dual, evaluating its transpose
is bounded by the operator norm times the norm of the input. Over the
reals, the bilinear operator norm is the supremum of signed evaluations
on the two unit spheres. The module also defines this supremum for algebraic
pairings, identifies it with the operator norm in finite dimensions, and
uses it to bound evaluations of the pairing and its transpose.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*,
  Chapter 6.
-/

public section

universe u v w

namespace ContinuousLinearMap

variable {𝕜 : Type u} [NontriviallyNormedField 𝕜]
variable {E₁ : Type v} {E₂ : Type w}
  [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
  [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]

/-- For a continuous linear map `A` into a strong dual, the norm of its transpose applied to
`u` is bounded by the operator norm of `A` times the norm of `u`.
Apply `ContinuousLinearMap.le_opNorm` to `A.flip` and use `ContinuousLinearMap.opNorm_flip`
to identify the operator norms. -/
theorem norm_flip_apply_le_opNorm
    (A : E₁ →L[𝕜] StrongDual 𝕜 E₂) (u : E₂) :
    ‖A.flip u‖ ≤ ‖A‖ * ‖u‖ := by
  simpa only [ContinuousLinearMap.opNorm_flip] using A.flip.le_opNorm u

end ContinuousLinearMap

namespace ContinuousLinearMap

variable {E₁ : Type v} {E₂ : Type w}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/-- The norm of a real continuous bilinear map is the supremum of its signed evaluations
over the two unit spheres. The supremum is zero when either sphere is empty. -/
theorem sSup_unitSpherePairing_eq_norm (A : E₁ →L[ℝ] StrongDual ℝ E₂) :
    sSup {r : ℝ | ∃ x : E₁, ∃ u : E₂, ‖x‖ = 1 ∧ ‖u‖ = 1 ∧ r = A x u} = ‖A‖ := by
  let S : Set ℝ := {r | ∃ x : E₁, ∃ u : E₂, ‖x‖ = 1 ∧ ‖u‖ = 1 ∧ r = A x u}
  change sSup S = ‖A‖
  have hupper : ∀ r ∈ S, r ≤ ‖A‖ := by
    rintro _ ⟨x, u, hx, hu, rfl⟩
    calc
      A x u ≤ ‖A x u‖ := le_abs_self _
      _ ≤ ‖A x‖ := by simpa [hu] using (A x).le_opNorm u
      _ ≤ ‖A‖ := by simpa [hx] using A.le_opNorm x
  have hbd : BddAbove S := ⟨‖A‖, hupper⟩
  have hnonneg : 0 ≤ sSup S := by
    rcases S.eq_empty_or_nonempty with hS | ⟨r, hr⟩
    · simp [hS, Real.sSup_empty]
    · rcases hr with ⟨x, u, hx, hu, rfl⟩
      by_cases h : 0 ≤ A x u
      · exact h.trans (le_csSup hbd ⟨x, u, hx, hu, rfl⟩)
      · have hm : -(A x u) ∈ S := ⟨x, -u, hx, by simpa using hu, by simp⟩
        exact (neg_nonneg.mpr (le_of_not_ge h)).trans (le_csSup hbd hm)
  refine le_antisymm ?_ ?_
  · rcases S.eq_empty_or_nonempty with hS | hS
    · rw [hS, Real.sSup_empty]
      exact norm_nonneg A
    · exact csSup_le hS hupper
  rw [← A.sSup_sphere_eq_norm]
  rcases (Metric.sphere (0 : E₁) 1).eq_empty_or_nonempty with hX | hX
  · simpa [hX, Real.sSup_empty] using hnonneg
  refine csSup_le (hX.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  change ‖A x‖ ≤ sSup S
  rw [← (A x).sSup_sphere_eq_norm]
  rcases (Metric.sphere (0 : E₂) 1).eq_empty_or_nonempty with hU | hU
  · simpa [hU, Real.sSup_empty] using hnonneg
  refine csSup_le (hU.image _) ?_
  rintro _ ⟨u, hu, rfl⟩
  have hx' := mem_sphere_zero_iff_norm.mp hx
  have hu' := mem_sphere_zero_iff_norm.mp hu
  have hp : A x u ∈ S := ⟨x, u, hx', hu', rfl⟩
  have hm : -(A x u) ∈ S := ⟨x, -u, hx', by simpa using hu', by simp⟩
  change ‖A x u‖ ≤ sSup S
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨(by simpa only [neg_neg] using neg_le_neg (le_csSup hbd hm)), le_csSup hbd hp⟩

end ContinuousLinearMap

namespace LinearMap

/-- The supremum of the signed values of a real bilinear form on pairs of unit vectors.
If either unit sphere is empty, the supremum is zero. -/
@[expose] noncomputable def unitSpherePairingSup {E₁ E₂ : Type*}
    [SeminormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [SeminormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    (A : E₁ →ₗ[ℝ] Module.Dual ℝ E₂) : ℝ :=
  sSup {r : ℝ | ∃ x : E₁, ∃ u : E₂, ‖x‖ = 1 ∧ ‖u‖ = 1 ∧ r = A x u}

/-- The supremum of the signed bilinear evaluations on pairs of unit vectors is nonnegative. -/
theorem unitSpherePairingSup_nonneg {E1 E2 : Type*} [SeminormedAddCommGroup E1] [NormedSpace ℝ E1]
    [FiniteDimensional ℝ E1] [SeminormedAddCommGroup E2] [NormedSpace ℝ E2] [FiniteDimensional ℝ E2]
    (A : E1 →ₗ[ℝ] Module.Dual ℝ E2) : 0 ≤ unitSpherePairingSup A := by
  classical
  set S : Set ℝ :=
      { r : ℝ | ∃ x : E1, ∃ u : E2, ‖x‖ = 1 ∧ ‖u‖ = 1 ∧ r = A x u } with hSdef
  have hOp : unitSpherePairingSup A = sSup S := by
    unfold unitSpherePairingSup
    rw [hSdef.symm]
  by_cases hS : S = ∅
  · have : unitSpherePairingSup A = 0 := by
      simp [hOp, hS, Real.sSup_empty]
    simp [this]
  · have hSne : S.Nonempty := Set.nonempty_iff_ne_empty.2 hS
    rcases hSne with ⟨r, hr⟩
    have hneg : (-r) ∈ S := by
      rcases hr with ⟨x, u, hx, hu, rfl⟩
      refine ⟨x, -u, hx, ?_, ?_⟩
      · simpa using hu
      · simp
    have hex : ∃ t ∈ S, 0 ≤ t := by
      by_cases hr0 : 0 ≤ r
      · exact ⟨r, hr, hr0⟩
      · have : 0 ≤ -r := neg_nonneg.mpr (le_of_not_ge hr0)
        exact ⟨-r, hneg, this⟩
    have : 0 ≤ sSup S := Real.sSup_nonneg' hex
    simpa [hOp] using this

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]

private theorem unitSpherePairings_eq_image (A : E₁ →ₗ[ℝ] Module.Dual ℝ E₂) :
    {r : ℝ | ∃ x : E₁, ∃ u : E₂, ‖x‖ = 1 ∧ ‖u‖ = 1 ∧ r = A x u} =
      (fun xu : E₁ × E₂ ↦ A.toContinuousBilinearMap xu.1 xu.2) ''
        Set.prod (Metric.sphere (0 : E₁) 1) (Metric.sphere (0 : E₂) 1) := by
  apply Set.ext
  intro r
  constructor
  · rintro ⟨x, u, hx, hu, rfl⟩
    exact ⟨(x, u), ⟨mem_sphere_zero_iff_norm.mpr hx, mem_sphere_zero_iff_norm.mpr hu⟩,
      toContinuousBilinearMap_apply A x u⟩
  · rintro ⟨⟨x, u⟩, ⟨hx, hu⟩, rfl⟩
    exact ⟨x, u, mem_sphere_zero_iff_norm.mp hx, mem_sphere_zero_iff_norm.mp hu,
      toContinuousBilinearMap_apply A x u⟩

/-- The signed supremum of a bilinear form on pairs of unit vectors equals the operator
norm of its continuous realization on finite-dimensional real normed spaces. -/
theorem unitSpherePairingSup_eq_norm (A : E₁ →ₗ[ℝ] Module.Dual ℝ E₂) :
    unitSpherePairingSup A = ‖A.toContinuousBilinearMap‖ := by
  rw [unitSpherePairingSup, unitSpherePairings_eq_image,
    ← ContinuousLinearMap.norm_eq_sSup_dualPairing_unitSpheres]

/-- The signed evaluations of a bilinear form on pairs of unit vectors in
finite-dimensional real normed spaces are bounded above. -/
theorem bddAbove_unitSpherePairings (A : E₁ →ₗ[ℝ] Module.Dual ℝ E₂) :
    BddAbove {r : ℝ | ∃ x : E₁, ∃ u : E₂, ‖x‖ = 1 ∧ ‖u‖ = 1 ∧ r = A x u} := by
  rw [unitSpherePairings_eq_image]
  exact ContinuousLinearMap.bddAbove_dualPairing_unitSpheres A.toContinuousBilinearMap

/-- Evaluation of a bilinear form at two unit vectors is bounded by its signed
unit-sphere pairing supremum. -/
theorem eval_le_unitSpherePairingSup (A : E₁ →ₗ[ℝ] Module.Dual ℝ E₂)
    {x : E₁} {u : E₂} (hx : ‖x‖ = 1) (hu : ‖u‖ = 1) :
    A x u ≤ unitSpherePairingSup A :=
  le_csSup (bddAbove_unitSpherePairings A) ⟨x, u, hx, hu, rfl⟩

/-- At a unit vector `x`, evaluation of the transposed functional `A.flip u` is bounded by
the signed unit-sphere pairing supremum times the norm of `u`. -/
theorem flip_apply_le_unitSpherePairingSup_mul_norm
    (A : E₁ →ₗ[ℝ] Module.Dual ℝ E₂) (u : E₂) {x : E₁} (hx : ‖x‖ = 1) :
    A.flip u x ≤ unitSpherePairingSup A * ‖u‖ := by
  rw [LinearMap.flip_apply]
  by_cases hu : u = 0
  · simp [hu]
  · let v : E₂ := ‖u‖⁻¹ • u
    have hv : ‖v‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hu
    have hscale : ‖u‖ • v = u := by
      simp [v, smul_smul, norm_ne_zero_iff.mpr hu]
    calc
      A x u = A x (‖u‖ • v) := by rw [hscale]
      _ = A x v * ‖u‖ := by rw [map_smul, smul_eq_mul, mul_comm]
      _ ≤ unitSpherePairingSup A * ‖u‖ :=
        mul_le_mul_of_nonneg_right (eval_le_unitSpherePairingSup A hx hv) (norm_nonneg u)

/-- The signed unit-sphere supremum of the transposed functional `A.flip u` is at most
the signed unit-sphere pairing supremum of `A` times the norm of `u`. -/
theorem unitSphereSup_flip_apply_le_mul_norm
    (A : E₁ →ₗ[ℝ] Module.Dual ℝ E₂) (u : E₂) :
    Module.Dual.unitSphereSup (A.flip u) ≤ unitSpherePairingSup A * ‖u‖ := by
  rw [Module.Dual.unitSphereSup_eq_dualNorm, dualNorm_eq_toContinuousLinearMap_norm,
    unitSpherePairingSup_eq_norm]
  have hflip : (A.flip u).toContinuousLinearMap = A.toContinuousBilinearMap.flip u := by
    apply ContinuousLinearMap.ext
    intro x
    calc
      (A.flip u).toContinuousLinearMap x = A x u := rfl
      _ = A.toContinuousBilinearMap.flip u x := by
        rw [ContinuousLinearMap.flip_apply, toContinuousBilinearMap_apply]
  rw [hflip]
  exact ContinuousLinearMap.norm_flip_apply_le_opNorm A.toContinuousBilinearMap u

end LinearMap

namespace ContinuousLinearMap

/-- The signed pairing supremum of a continuous bilinear map on finite-dimensional real
normed spaces is the supremum, over unit vectors in the first space, of the signed
unit-sphere suprema of the corresponding linear functionals on the second space. -/
theorem unitSpherePairingSup_eq_sSup_dualSphereSup {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) :
    let A' := (ContinuousLinearMap.coeLM ℝ).comp A.toLinearMap
    LinearMap.unitSpherePairingSup A' =
      sSup {r : ℝ | ∃ x : E₁, ‖x‖ = 1 ∧ r = Module.Dual.unitSphereSup (A' x)} := by
  intro A'
  have hslice (x : E₁) : Module.Dual.unitSphereSup (A' x) = ‖A x‖ := by
    rw [StrongDual.norm_eq_sSup_eval_unitSphere]
    unfold Module.Dual.unitSphereSup
    congr 1
    apply Set.ext
    intro r
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, mem_sphere_zero_iff_norm.mpr hu, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, mem_sphere_zero_iff_norm.mp hu, rfl⟩
  simp only [hslice]
  change sSup {r : ℝ | ∃ x : E₁, ∃ u : E₂, ‖x‖ = 1 ∧ ‖u‖ = 1 ∧ r = A x u} = _
  rw [A.sSup_unitSpherePairing_eq_norm, ← A.sSup_sphere_eq_norm]
  congr 1
  apply Set.ext
  intro r
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, mem_sphere_zero_iff_norm.mp hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, mem_sphere_zero_iff_norm.mpr hx, rfl⟩

end ContinuousLinearMap

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Qiming Dai
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/glowinski_admm_counterexample/README.md (formalization contributor).
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.ProjectionCycle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Strict supports from cyclic coordinates

An auxiliary projection cycle uses cyclic shifts of coordinate basis vectors.
The first-block vertices are obtained by applying a linear map built from a
predecessor shift and a resolvent. For a positive factor this map is injective
and commutes with the cyclic shift.

In both blocks the corresponding normals coincide with the auxiliary vertices.
The equal norms and distinct vertices give strict support against the origin
and every other phase, with the additional upper bound of two on the factor
in the second block.

## References

* Benqi Liu, Qiming Dai, and Zaiwen Wen,
  *The multiplier step size in classical two-block ADMM: convergence and counterexamples* (2026).
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace ConsensusADMM.ProjectionCycle

universe u
variable {N : ℕ} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Subtracting an isometry from a scalar multiple of identity is injective
when the scalar has absolute value different from one. -/
theorem scalar_sub_isometry_injective (U : E ≃ₗᵢ[ℝ] E) (c : ℝ)
    (hc : |c| ≠ 1) : Function.Injective (c • (LinearMap.id : E →ₗ[ℝ] E) - U.toLinearMap) := by
  apply (LinearMap.ker_eq_bot).mp
  rw [LinearMap.ker_eq_bot']
  intro x hx
  change c • x - U x = 0 at hx
  have hrel : c • x = U x := sub_eq_zero.mp hx
  have hnorm := congrArg norm hrel
  rw [norm_smul, Real.norm_eq_abs, U.norm_map] at hnorm
  have hzero : ‖x‖ = 0 := by
    apply (mul_eq_zero.mp (show (|c| - 1) * ‖x‖ = 0 by nlinarith)).resolve_left
    exact sub_ne_zero.mpr hc
  exact norm_eq_zero.mp hzero

noncomputable section

/-- The multiplier at each phase is its coordinate unit vector scaled by `γ`. -/
def auxiliaryNu (γ : ℝ) (i : ZMod N) : EuclideanSpace ℝ (ZMod N) :=
  γ • EuclideanSpace.single i 1

/-- The second-block phase vector is its unit vector plus `γ - 1` times the predecessor unit vector. -/
def auxiliarySecondEta (γ : ℝ) (i : ZMod N) : EuclideanSpace ℝ (ZMod N) :=
  EuclideanSpace.single i 1 + (γ - 1) • EuclideanSpace.single (i - 1) 1

/-- For a nonzero factor, the multiplier residual is the current unit vector minus
the predecessor unit vector. -/
theorem auxiliary_residual {γ : ℝ} (hγ : γ ≠ 0) (i : ZMod N) :
    residual γ (auxiliaryNu γ) i =
      EuclideanSpace.single i 1 - EuclideanSpace.single (i - 1) 1 := by
  simp [residual, auxiliaryNu, ← smul_sub, smul_smul, hγ]

/-- For a nonzero factor, the second-block normal equals its phase vector. -/
theorem auxiliary_secondNormal [NeZero N] {γ : ℝ} (hγ : γ ≠ 0) (i : ZMod N) :
    secondNormal γ (auxiliaryNu γ) i = auxiliarySecondEta γ i := by
  rw [secondNormal_apply, auxiliary_residual hγ]
  simp only [auxiliaryNu, auxiliarySecondEta, sub_smul, one_smul]
  abel

variable [NeZero N]

/-- The orthogonal coordinate permutation advancing one cyclic basis vector. -/
def coordinateShift : EuclideanSpace ℝ (ZMod N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ZMod N) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.addRight (1 : ZMod N))

/-- The cyclic coordinate shift sends the unit vector at `i` to the unit vector at `i + 1`. -/
theorem coordinateShift_single (i : ZMod N) :
    coordinateShift (EuclideanSpace.single i (1 : ℝ)) =
      EuclideanSpace.single (i + 1) (1 : ℝ) := by
  exact EuclideanSpace.piLpCongrLeft_single (Equiv.addRight (1 : ZMod N)) i 1

/-- The inverse cyclic coordinate shift sends the unit vector at `i` to the unit vector at `i - 1`. -/
theorem coordinateShift_symm_single (i : ZMod N) :
    coordinateShift.symm (EuclideanSpace.single i (1 : ℝ)) =
      EuclideanSpace.single (i - 1) (1 : ℝ) := by
  apply coordinateShift.injective
  rw [LinearIsometryEquiv.apply_symm_apply, coordinateShift_single, sub_add_cancel]

/-- The linear equivalence with forward map `x ↦ c • x - coordinateShift.symm x`
when `|c| ≠ 1`. -/
def predecessorResolvent (c : ℝ) (hc : |c| ≠ 1) :
    EuclideanSpace ℝ (ZMod N) ≃ₗ[ℝ] EuclideanSpace ℝ (ZMod N) :=
  LinearEquiv.ofInjectiveEndo
    (c • LinearMap.id - coordinateShift.symm.toLinearMap)
    (scalar_sub_isometry_injective (coordinateShift (N := N)).symm c hc)

/-- The forward predecessor resolvent subtracts the inverse shift from scalar multiplication. -/
theorem predecessorResolvent_apply (c : ℝ) (hc : |c| ≠ 1)
    (x : EuclideanSpace ℝ (ZMod N)) :
    predecessorResolvent c hc x = c • x - coordinateShift.symm x := rfl

/-- The resolvent commutes with cyclic shifts. -/
theorem predecessorResolvent_shift (c : ℝ) (hc : |c| ≠ 1)
    (x : EuclideanSpace ℝ (ZMod N)) :
    predecessorResolvent c hc (coordinateShift x) =
      coordinateShift (predecessorResolvent c hc x) := by
  simp [predecessorResolvent_apply]

/-- The inverse resolvent also commutes with cyclic shifts. -/
theorem predecessorResolvent_symm_shift (c : ℝ) (hc : |c| ≠ 1)
    (x : EuclideanSpace ℝ (ZMod N)) :
    (predecessorResolvent c hc).symm (coordinateShift x) =
      coordinateShift ((predecessorResolvent c hc).symm x) := by
  apply (predecessorResolvent c hc).injective
  rw [LinearEquiv.apply_symm_apply, predecessorResolvent_shift,
    LinearEquiv.apply_symm_apply]

/-- The first-block coordinate map applies the scalar-minus-predecessor operator with
coefficient `1 + γ`, then the negative predecessor shift, then the inverse resolvent at two. -/
def firstVertexCoordinateMap (γ : ℝ) :
    EuclideanSpace ℝ (ZMod N) →ₗ[ℝ] EuclideanSpace ℝ (ZMod N) :=
  (predecessorResolvent 2 (by norm_num)).symm.toLinearMap.comp
    ((-coordinateShift.symm.toLinearMap).comp
      ((1 + γ) • LinearMap.id - coordinateShift.symm.toLinearMap))

/-- The first-block coordinate map is injective for positive factors. -/
theorem firstVertexCoordinateMap_injective {γ : ℝ} (hγ : 0 < γ) :
    Function.Injective (firstVertexCoordinateMap (N := N) γ) := by
  apply (predecessorResolvent 2 (by norm_num)).symm.injective.comp
  apply (neg_injective.comp coordinateShift.symm.injective).comp
  apply scalar_sub_isometry_injective (coordinateShift (N := N)).symm (1 + γ)
  rw [abs_of_pos (show 0 < 1 + γ by linarith)]
  linarith

/-- The first-block coordinate map commutes with the cyclic coordinate shift. -/
theorem firstVertexCoordinateMap_shift (γ : ℝ) (x : EuclideanSpace ℝ (ZMod N)) :
    firstVertexCoordinateMap γ (coordinateShift x) =
      coordinateShift (firstVertexCoordinateMap γ x) := by
  change (predecessorResolvent 2 (by norm_num)).symm
      (-coordinateShift.symm ((1 + γ) • coordinateShift x - coordinateShift.symm (coordinateShift x))) =
    coordinateShift ((predecessorResolvent 2 (by norm_num)).symm
      (-coordinateShift.symm ((1 + γ) • x - coordinateShift.symm x)))
  rw [show -coordinateShift.symm ((1 + γ) • coordinateShift x -
      coordinateShift.symm (coordinateShift x)) =
      coordinateShift (-coordinateShift.symm ((1 + γ) • x - coordinateShift.symm x)) by simp]
  exact predecessorResolvent_symm_shift 2 (by norm_num) _

/-- The first-block phase vector is the image of its unit vector under the first-block
coordinate map, minus the difference of the current and predecessor unit vectors. -/
def auxiliaryFirstEta (γ : ℝ) (i : ZMod N) : EuclideanSpace ℝ (ZMod N) :=
  firstVertexCoordinateMap γ (EuclideanSpace.single i 1) - EuclideanSpace.single i 1 +
    EuclideanSpace.single (i - 1) 1

/-- For a nonzero factor, the first-block vertex is the image of its unit vector
under the first-block coordinate map. -/
theorem auxiliary_firstVertex {γ : ℝ} (hγ : γ ≠ 0) (i : ZMod N) :
    xVertex γ (auxiliaryFirstEta γ) (auxiliaryNu γ) i =
      firstVertexCoordinateMap γ (EuclideanSpace.single i 1) := by
  rw [xVertex_apply, auxiliary_residual hγ, auxiliaryFirstEta]
  abel

/-- The first-block phase vectors and multipliers have orthogonal cyclic symmetry. -/
theorem auxiliary_first_symmetry (γ : ℝ) :
    HasOrthogonalCyclicSymmetry (auxiliaryFirstEta (N := N) γ) (auxiliaryNu γ) := by
  refine ⟨coordinateShift, fun i ↦ ⟨?_, ?_⟩⟩
  · simp only [auxiliaryFirstEta, map_add, map_sub, ← firstVertexCoordinateMap_shift,
      coordinateShift_single]
    simp
  · simp [auxiliaryNu, coordinateShift_single]

/-- The second-block phase vectors and multipliers have orthogonal cyclic symmetry. -/
theorem auxiliary_second_symmetry (γ : ℝ) :
    HasOrthogonalCyclicSymmetry (auxiliarySecondEta (N := N) γ) (auxiliaryNu γ) := by
  refine ⟨coordinateShift, fun i ↦ ⟨?_, ?_⟩⟩
  · simp [auxiliarySecondEta, coordinateShift_single]
  · simp [auxiliaryNu, coordinateShift_single]

/-- For a nonzero factor, the first-block normal is the image of its unit vector
under the first-block coordinate map. -/
theorem auxiliary_firstNormal {γ : ℝ} (hγ : γ ≠ 0) (i : ZMod N) :
    firstNormal γ (auxiliaryFirstEta γ) (auxiliaryNu γ) i =
      firstVertexCoordinateMap γ (EuclideanSpace.single i 1) := by
  let e := EuclideanSpace.single i (1 : ℝ)
  let x := firstVertexCoordinateMap γ e
  have hprev : firstVertexCoordinateMap γ (EuclideanSpace.single (i - 1) 1) =
      coordinateShift.symm x := by
    apply coordinateShift.injective
    rw [← firstVertexCoordinateMap_shift, coordinateShift_single, sub_add_cancel,
      LinearIsometryEquiv.apply_symm_apply]
  have hres : (2 : ℝ) • x - coordinateShift.symm x =
      -coordinateShift.symm ((1 + γ) • e - coordinateShift.symm e) := by
    rw [← predecessorResolvent_apply]
    change predecessorResolvent 2 (by norm_num)
      ((predecessorResolvent 2 (by norm_num)).symm _) = _
    exact LinearEquiv.apply_symm_apply _ _
  rw [firstNormal_apply, auxiliary_firstVertex hγ]
  change auxiliaryFirstEta γ (i - 1) - auxiliaryNu γ (i - 1) - x = x
  rw [auxiliaryFirstEta, hprev, auxiliaryNu]
  apply sub_eq_zero.mp
  have halg : (coordinateShift.symm x - EuclideanSpace.single (i - 1) 1 +
      EuclideanSpace.single (i - 1 - 1) 1 - γ • EuclideanSpace.single (i - 1) 1 - x) - x =
      -(((2 : ℝ) • x - coordinateShift.symm x) -
        (-coordinateShift.symm ((1 + γ) • e - coordinateShift.symm e))) := by
    simp only [map_sub, map_add, map_smul, e, coordinateShift_symm_single, add_smul, one_smul,
      two_smul]
    abel
  rw [halg, hres, sub_self, neg_zero]

/-- For a positive factor, each first-block normal strictly supports its vertex
against the origin and every other phase. -/
theorem auxiliary_first_strict {γ : ℝ} (hγ : 0 < γ) :
    StrictNonselfSupports (xVertex γ (auxiliaryFirstEta (N := N) γ) (auxiliaryNu γ))
      (firstNormal γ (auxiliaryFirstEta γ) (auxiliaryNu γ)) := by
  have hx : xVertex γ (auxiliaryFirstEta (N := N) γ) (auxiliaryNu γ) =
      fun i ↦ firstVertexCoordinateMap γ (EuclideanSpace.single i 1) :=
    funext (auxiliary_firstVertex hγ.ne')
  have ha : firstNormal γ (auxiliaryFirstEta (N := N) γ) (auxiliaryNu γ) =
      fun i ↦ firstVertexCoordinateMap γ (EuclideanSpace.single i 1) :=
    funext (auxiliary_firstNormal hγ.ne')
  rw [hx, ha]
  apply strictNonselfSupports_self
  · exact (firstVertexCoordinateMap_injective hγ).comp
      EuclideanSpace.orthonormal_single.linearIndependent.injective
  · intro i hi
    have hz : EuclideanSpace.single i (1 : ℝ) = 0 :=
      (firstVertexCoordinateMap_injective hγ) (by simpa using hi)
    exact EuclideanSpace.orthonormal_single.ne_zero i hz
  · apply cyclic_statistic_constant
    intro i
    rw [← coordinateShift_single, firstVertexCoordinateMap_shift, LinearIsometryEquiv.norm_map]

/-- For a factor between zero and two, each second-block normal strictly supports
its vertex against the origin and every other phase. -/
theorem auxiliary_second_strict {γ : ℝ} (hγ : 0 < γ) (hγtwo : γ < 2) :
    StrictNonselfSupports (auxiliarySecondEta (N := N) γ) (secondNormal γ (auxiliaryNu γ)) := by
  have hc : secondNormal γ (auxiliaryNu (N := N) γ) = auxiliarySecondEta γ :=
    funext (auxiliary_secondNormal hγ.ne')
  rw [hc]
  let L : EuclideanSpace ℝ (ZMod N) →ₗ[ℝ] EuclideanSpace ℝ (ZMod N) :=
    LinearMap.id + (γ - 1) • coordinateShift.symm.toLinearMap
  have hL : Function.Injective L := by
    apply (LinearMap.ker_eq_bot).mp
    rw [LinearMap.ker_eq_bot']
    intro x hx
    change x + (γ - 1) • coordinateShift.symm x = 0 at hx
    have hrel : x = -((γ - 1) • coordinateShift.symm x) := eq_neg_of_add_eq_zero_left hx
    have hnorm := congrArg norm hrel
    rw [norm_neg, norm_smul, Real.norm_eq_abs, LinearIsometryEquiv.norm_map] at hnorm
    have hlt : |γ - 1| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hz : ‖x‖ = 0 := by
      by_contra hzero
      have hpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (fun h ↦ hzero h.symm)
      have hlt' := mul_lt_mul_of_pos_right hlt hpos
      rw [one_mul, ← hnorm] at hlt'
      exact (lt_irrefl _ hlt')
    exact norm_eq_zero.mp hz
  have hformula (i : ZMod N) : auxiliarySecondEta γ i = L (EuclideanSpace.single i 1) := by
    simp [auxiliarySecondEta, L, coordinateShift_symm_single]
  apply strictNonselfSupports_self
  · intro i j hij
    simp only [hformula] at hij
    exact EuclideanSpace.orthonormal_single.linearIndependent.injective (hL hij)
  · intro i hi
    rw [hformula] at hi
    have hz : EuclideanSpace.single i (1 : ℝ) = 0 := hL (by simpa using hi)
    exact EuclideanSpace.orthonormal_single.ne_zero i hz
  · apply cyclic_statistic_constant
    intro i
    have hshift : coordinateShift (auxiliarySecondEta γ i) = auxiliarySecondEta γ (i + 1) := by
      simp [auxiliarySecondEta, coordinateShift_single]
    rw [← hshift, LinearIsometryEquiv.norm_map]

end
end ConsensusADMM.ProjectionCycle

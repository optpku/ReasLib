/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.NormNum

/-!
# The scalar coordinate of one-dimensional Euclidean space

The unique coordinate gives a norm- and distance-preserving continuous linear
equivalence between one-dimensional real Euclidean space and `ℝ`. Extracting
the coordinate is the same as pairing with the coordinate unit vector, and
multiplying that unit vector by the coordinate reconstructs the input.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 16
  (transport between the real line and one-dimensional Euclidean space).
-/

public section

open InnerProductSpace

/-- The canonical embedding of `ℝ` into `EuclideanSpace ℝ (Fin 1)`. -/
@[expose] noncomputable def realToEuclidean1 : ℝ → EuclideanSpace ℝ (Fin 1) :=
  fun t ↦ EuclideanSpace.single 0 t

/-- Read the unique coordinate of `EuclideanSpace ℝ (Fin 1)`. -/
@[expose] def euclidean1ToReal : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0

namespace EuclideanSpace.Scalar

/-- The canonical embedding `ℝ → ℝ¹` is continuous. -/
lemma continuous_realToEuclidean1 : Continuous realToEuclidean1 := by
  refine (isometry_iff_dist_eq.mpr ?_ : Isometry realToEuclidean1).continuous
  intro x y
  exact PiLp.dist_single_same (p := 2) (β := fun _ : Fin 1 => ℝ) 0 x y

/-- The canonical continuous linear equivalence between the scalar Euclidean space and `ℝ`. -/
noncomputable abbrev equiv : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
  PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ)

/-- The scalar equivalence evaluates the unique coordinate. -/
theorem equiv_apply (x : EuclideanSpace ℝ (Fin 1)) : equiv x = x 0 := by
  exact PiLp.equivOfUnique_apply 2 ℝ (fun _ : Fin 1 ↦ ℝ) x

/-- The scalar equivalence preserves the norm. -/
theorem norm_equiv (x : EuclideanSpace ℝ (Fin 1)) : ‖equiv x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq]
  simp [equiv, PiLp.equivOfUnique_apply, Real.sqrt_sq_eq_abs]

/-- The inverse scalar equivalence preserves the norm. -/
theorem norm_equiv_symm (r : ℝ) : ‖equiv.symm r‖ = ‖r‖ := by
  rw [EuclideanSpace.norm_eq]
  simp [equiv, PiLp.equivOfUnique_symm_apply, Real.sqrt_sq_eq_abs]

/-- The unit coordinate vector in the scalar Euclidean space. -/
@[expose] noncomputable def unitVector : EuclideanSpace ℝ (Fin 1) :=
  equiv.symm 1

/-- The unit coordinate vector has norm one. -/
theorem norm_unitVector : ‖unitVector‖ = 1 := by
  rw [unitVector, norm_equiv_symm]
  norm_num

/-- The scalar coordinate is pairing with the unit coordinate vector. -/
@[expose] noncomputable def coordinate : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  innerSL ℝ unitVector

/-- Pairing with the unit coordinate vector evaluates the unique coordinate. -/
theorem coordinate_eq_equiv (x : EuclideanSpace ℝ (Fin 1)) : coordinate x = equiv x := by
  simp [coordinate, unitVector, equiv, PiLp.equivOfUnique_symm_apply,
    PiLp.inner_apply]

/-- Every scalar Euclidean vector is its coordinate times the unit vector. -/
theorem coordinate_smul_unitVector (x : EuclideanSpace ℝ (Fin 1)) :
    coordinate x • unitVector = x := by
  apply equiv.injective
  rw [map_smul, coordinate_eq_equiv]
  simp [unitVector]

/-- Pairing after scalar multiplication of the unit vector is composition with the
scalar coordinate functional. -/
theorem toDual_smul_unitVector (r : ℝ) :
    (toDual ℝ (EuclideanSpace ℝ (Fin 1))) (r • unitVector) =
      (toDual ℝ ℝ) r ∘L coordinate := by
  ext x
  rw [toDual_apply_apply, ContinuousLinearMap.comp_apply, toDual_apply_apply,
    coordinate, innerSL_apply_apply, inner_smul_left]
  rw [starRingEnd_apply, star_trivial, Real.inner_apply]

/-- Lifting a scalar multiple through the unique coordinate is scalar multiplication
of the identity map. -/
theorem scalarLift_comp_coordinate (r : ℝ) :
    ((ContinuousLinearMap.toSpanSingleton ℝ r).comp coordinate).smulRight unitVector =
      r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, smul_apply,
    ContinuousLinearMap.id_apply]
  rw [mul_comm, mul_smul, coordinate_smul_unitVector]

/-- The scalar coordinate preserves distances. -/
theorem dist_coordinate (x y : EuclideanSpace ℝ (Fin 1)) :
    dist (coordinate x) (coordinate y) = dist x y := by
  calc
    dist (coordinate x) (coordinate y) = ‖coordinate (x - y)‖ := by
      rw [dist_eq_norm, map_sub]
    _ = ‖equiv (x - y)‖ := by rw [coordinate_eq_equiv]
    _ = ‖x - y‖ := norm_equiv _
    _ = dist x y := by rw [dist_eq_norm]

/-- The scalar equivalence preserves distances. -/
theorem dist_equiv (x y : EuclideanSpace ℝ (Fin 1)) :
    dist (equiv x) (equiv y) = dist x y := by
  calc
    dist (equiv x) (equiv y) = ‖equiv (x - y)‖ := by
      rw [dist_eq_norm, map_sub]
    _ = ‖x - y‖ := norm_equiv _
    _ = dist x y := by rw [dist_eq_norm]

end EuclideanSpace.Scalar

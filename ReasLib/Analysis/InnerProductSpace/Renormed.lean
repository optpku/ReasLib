/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InnerProductSpace.Monotone.Invertible
public import Mathlib.Topology.UniformSpace.Equiv

/-!
# Hilbert spaces with an inverse-weighted inner product

A self-adjoint, strongly monotone bounded linear operator `U` on a real Hilbert
space defines the pairing `(x, y) ↦ ⟪U⁻¹ x, y⟫`. The type
`ContinuousLinearMap.Renormed` equips the original vectors with this inner product
and its induced norm. Two-sided norm bounds make the identity on underlying vectors a
uniform equivalence and transfer completeness to the new metric.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, Chapter 20.
-/

public section

open scoped InnerProductSpace

universe u

noncomputable section

namespace ContinuousLinearMap

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The vectors of a real inner product space equipped with the inverse-weighted inner
product `(x, y) ↦ ⟪U⁻¹ x, y⟫_ℝ` when `U` is self-adjoint and strongly monotone. -/
@[expose] def Renormed (U : H →L[ℝ] H) (_hU_self : IsSelfAdjoint U) {α : ℝ}
    (_hU_strong : U.toLinearMap.IsStronglyMonotone α) : Type u := H

namespace Renormed

/-- Recover the underlying vector of an element of the renormed space. -/
@[expose] def down {U : H →L[ℝ] H} {hU_self : IsSelfAdjoint U} {α : ℝ}
    {hU_strong : U.toLinearMap.IsStronglyMonotone α} (x : Renormed U hU_self hU_strong) : H :=
  x

variable (U : H →L[ℝ] H) (hU_self : IsSelfAdjoint U) {α : ℝ}
    (hU_strong : U.toLinearMap.IsStronglyMonotone α)

/-- Coerce a renormed vector to its underlying vector in the original space. -/
instance instCoe : CoeOut (Renormed U hU_self hU_strong) H := ⟨down⟩

/-- Regard a vector in the original space as a vector in the renormed space. -/
@[expose] def up (x : H) : Renormed U hU_self hU_strong := x

/-- The underlying vector of an embedded vector is the original vector. -/
@[simp] theorem down_up (x : H) : (up U hU_self hU_strong x).down = x := rfl

/-- Embedding the underlying vector recovers the renormed vector. -/
@[simp] theorem up_down (x : Renormed U hU_self hU_strong) :
    up U hU_self hU_strong x.down = x := rfl

/-- Renormed vectors with the same underlying vector are equal. -/
@[ext] theorem ext {x y : Renormed U hU_self hU_strong} (hxy : x.down = y.down) : x = y :=
  hxy

/-- The identity-on-vectors bijection from the renormed space to the original space. -/
@[expose] def equiv : Renormed U hU_self hU_strong ≃ H where
  toFun := down
  invFun := up U hU_self hU_strong
  left_inv := up_down U hU_self hU_strong
  right_inv := down_up U hU_self hU_strong

/-- Addition, negation and zero are transported from the original space. -/
instance instAddCommGroup : AddCommGroup (Renormed U hU_self hU_strong) :=
  (equiv U hU_self hU_strong).addCommGroup

/-- Real scalar multiplication agrees with scalar multiplication of the underlying vectors. -/
instance instModule : Module ℝ (Renormed U hU_self hU_strong) where
  smul r x := up U hU_self hU_strong (r • x.down)
  one_smul x := by
    change (1 : ℝ) • x.down = x.down
    exact one_smul ℝ _
  mul_smul r s x := by
    change (r * s) • x.down = r • (s • x.down)
    exact mul_smul r s _
  smul_zero r := by
    change r • (0 : H) = (0 : H)
    exact smul_zero r
  smul_add r x y := by
    change r • (x.down + y.down) = r • x.down + r • y.down
    exact smul_add r _ _
  add_smul r s x := by
    change (r + s) • x.down = r • x.down + s • x.down
    exact add_smul r s _
  zero_smul x := by
    change (0 : ℝ) • x.down = (0 : H)
    exact zero_smul ℝ _


/-- The inverse-weighted pairing defines an inner product on the renormed vectors. -/
@[expose, reducible] def innerProductSpaceCore :
    InnerProductSpace.Core ℝ (Renormed U hU_self hU_strong) := by
  have hInv := isInvertible_of_selfAdjoint_stronglyMonotone U hU_self hU_strong
  refine
    { inner := fun x y ↦ ⟪U.inverse x.down, y.down⟫_ℝ
      conj_inner_symm := ?_
      re_inner_nonneg := ?_
      add_left := ?_
      smul_left := ?_
      definite := ?_ }
  · intro x y
    change ⟪U.inverse y.down, x.down⟫_ℝ = ⟪U.inverse x.down, y.down⟫_ℝ
    calc
      ⟪U.inverse y.down, x.down⟫_ℝ = ⟪y.down, U.inverse x.down⟫_ℝ := by
        simpa only [hInv.self_apply_inverse] using
          inner_inverse_map U hU_self hU_strong y.down (U.inverse x.down)
      _ = _ := real_inner_comm _ _
  · intro x
    change 0 ≤ ⟪U.inverse x.down, x.down⟫_ℝ
    have h := hU_strong.ineq (U.inverse x.down)
    rw [show U.toLinearMap (U.inverse x.down) = x.down from hInv.self_apply_inverse _] at h
    rw [real_inner_comm] at h
    exact (mul_nonneg hU_strong.pos.le (sq_nonneg _)).trans h
  · intro x y z
    change ⟪U.inverse (x.down + y.down), z.down⟫_ℝ =
      ⟪U.inverse x.down, z.down⟫_ℝ + ⟪U.inverse y.down, z.down⟫_ℝ
    rw [map_add, inner_add_left]
  · intro x y r
    change ⟪U.inverse (r • x.down), y.down⟫_ℝ =
      (starRingEnd ℝ) r * ⟪U.inverse x.down, y.down⟫_ℝ
    simp only [map_smul, real_inner_smul_left, conj_trivial]
  · intro x hx
    change ⟪U.inverse x.down, x.down⟫_ℝ = 0 at hx
    have h := hU_strong.ineq (U.inverse x.down)
    rw [show U.toLinearMap (U.inverse x.down) = x.down from hInv.self_apply_inverse _,
      real_inner_comm, hx] at h
    have hz : U.inverse x.down = 0 := by
      by_contra hnz
      exact (not_lt_of_ge h) (mul_pos hU_strong.pos (pow_pos (norm_pos_iff.mpr hnz) 2))
    change x.down = (0 : H)
    rw [← hInv.self_apply_inverse x.down, hz, map_zero]

/-- The canonical inner product core is the inverse-weighted core. -/
instance instInnerProductSpaceCore : InnerProductSpace.Core ℝ (Renormed U hU_self hU_strong) :=
  innerProductSpaceCore U hU_self hU_strong

/-- The norm and metric are induced by the inverse-weighted inner product. -/
instance instNormedAddCommGroup : NormedAddCommGroup (Renormed U hU_self hU_strong) :=
  (innerProductSpaceCore U hU_self hU_strong).toNormedAddCommGroup

/-- The renormed space carries the inner product induced by the inverse of the weighting operator. -/
instance instInnerProductSpace : InnerProductSpace ℝ (Renormed U hU_self hU_strong) :=
  InnerProductSpace.ofCore (innerProductSpaceCore U hU_self hU_strong).toCore

/-- The renormed inner product of embedded vectors is their inverse-weighted original pairing. -/
theorem inner_up_up (x y : H) :
    ⟪up U hU_self hU_strong x, up U hU_self hU_strong y⟫_ℝ = ⟪U.inverse x, y⟫_ℝ :=
  rfl

private theorem norm_sq_eq_inner_inverse (x : Renormed U hU_self hU_strong) :
    ‖x‖ ^ 2 = ⟪U.inverse x.down, x.down⟫_ℝ :=
  (real_inner_self_eq_norm_sq x).symm

private theorem norm_le_sqrt_inverse_norm_mul_original_norm
    (x : Renormed U hU_self hU_strong) :
    ‖x‖ ≤ Real.sqrt ‖U.inverse‖ * ‖x.down‖ := by
  apply (sq_le_sq₀ (norm_nonneg x) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1
  rw [mul_pow, Real.sq_sqrt (norm_nonneg _), norm_sq_eq_inner_inverse]
  calc
    ⟪U.inverse x.down, x.down⟫_ℝ ≤ ‖U.inverse x.down‖ * ‖x.down‖ := real_inner_le_norm _ _
    _ ≤ (‖U.inverse‖ * ‖x.down‖) * ‖x.down‖ :=
      mul_le_mul_of_nonneg_right (U.inverse.le_opNorm _) (norm_nonneg _)
    _ = ‖U.inverse‖ * ‖x.down‖ ^ 2 := by rw [pow_two, mul_assoc]

private theorem original_norm_le_opNorm_div_sqrt_mul_norm
    (x : Renormed U hU_self hU_strong) :
    ‖x.down‖ ≤ ‖U‖ / Real.sqrt α * ‖x‖ := by
  have hInv := isInvertible_of_selfAdjoint_stronglyMonotone U hU_self hU_strong
  let z : H := U.inverse x.down
  have hx : U z = x.down := hInv.self_apply_inverse _
  have hα : 0 < Real.sqrt α := Real.sqrt_pos.2 hU_strong.pos
  have hz : Real.sqrt α * ‖z‖ ≤ ‖x‖ := by
    apply (sq_le_sq₀ (mul_nonneg hα.le (norm_nonneg _)) (norm_nonneg x)).1
    rw [mul_pow, Real.sq_sqrt hU_strong.pos.le, norm_sq_eq_inner_inverse]
    calc
      α * ‖z‖ ^ 2 ≤ ⟪U z, z⟫_ℝ := hU_strong.ineq z
      _ = ⟪U.inverse x.down, x.down⟫_ℝ := by rw [hx, real_inner_comm]
  calc
    ‖x.down‖ = ‖U z‖ := congrArg norm hx.symm
    _ ≤ ‖U‖ * ‖z‖ := U.le_opNorm z
    _ = (‖U‖ / Real.sqrt α) * (Real.sqrt α * ‖z‖) := by
      rw [← mul_assoc, div_mul_cancel₀ _ hα.ne']
    _ ≤ (‖U‖ / Real.sqrt α) * ‖x‖ :=
      mul_le_mul_of_nonneg_left hz (div_nonneg (norm_nonneg _) hα.le)

/-- The identity-on-vectors bijection is a uniform equivalence, by the two norm comparisons
between the inverse-weighted and original metrics. -/
def uniformEquiv : Renormed U hU_self hU_strong ≃ᵤ H := by
  have hanti : AntilipschitzWith (Real.toNNReal (Real.sqrt ‖U.inverse‖))
      (down : Renormed U hU_self hU_strong → H) := by
    refine AntilipschitzWith.of_le_mul_dist ?_
    intro x y
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
    exact norm_le_sqrt_inverse_norm_mul_original_norm U hU_self hU_strong (x - y)
  have hlip : LipschitzWith (Real.toNNReal (‖U‖ / Real.sqrt α))
      (down : Renormed U hU_self hU_strong → H) := by
    refine LipschitzWith.of_dist_le_mul ?_
    intro x y
    rw [dist_eq_norm, dist_eq_norm,
      Real.coe_toNNReal _ (div_nonneg (norm_nonneg U) (Real.sqrt_nonneg α))]
    exact original_norm_le_opNorm_div_sqrt_mul_norm U hU_self hU_strong (x - y)
  exact (equiv U hU_self hU_strong).toUniformEquivOfIsUniformInducing
    (hanti.isUniformInducing hlip.uniformContinuous)

/-- The inverse-weighted metric is complete when the original space is complete. -/
instance instCompleteSpace : CompleteSpace (Renormed U hU_self hU_strong) :=
  (uniformEquiv U hU_self hU_strong).completeSpace_iff.2 inferInstance

end Renormed
end ContinuousLinearMap

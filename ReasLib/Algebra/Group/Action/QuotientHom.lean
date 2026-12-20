/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Algebra.Group.Subgroup.Pointwise

/-!
# Equivariant maps from coset spaces

A `G`-equivariant map from `G ⧸ H` to `G ⧸ K` is determined by its value
at the identity coset. If that value is `γK`, the map sends `gH` to `gγK`.
The coset `γK` is fixed by `H` exactly when `γ⁻¹ H γ` is contained in `K`.

More generally, an `H`-fixed point `x` of a `G`-action defines the equivariant
orbit map `gH ↦ g • x`, which factors through the quotient by the stabilizer of `x`.
-/

@[expose] public section

universe u

open scoped Pointwise
open QuotientGroup

variable {G : Type u} [Group G] {H K : Subgroup G}

/-- A `G`-equivariant map `α : G ⧸ H → G ⧸ K` is determined by the image of the base
coset `eH`; if `α(eH) = γK`, then `α(gH) = gγK` for every `g : G`. -/
-- Proof sketch: every coset `gH` is `g • eH`, so equivariance gives
-- `α (gH) = g • α (eH) = g • γK`, and the quotient action identifies `g • γK` with `(g * γ)K`.
theorem quotient_mulActionHom_apply_coe_eq_coe_mul_of_apply_one
    (α : G ⧸ H →[G] G ⧸ K) (γ : G) (g : G)
    (hα : α ((1 : G) : G ⧸ H) = (γ : G ⧸ K)) :
    α (g : G ⧸ H) = ((g * γ : G) : G ⧸ K) := by
  -- Rewrite `gH` as `g • eH` and use equivariance to move `g` through `α`.
  calc
    α (g : G ⧸ H) = α (g • ((1 : G) : G ⧸ H)) := by simp
    _ = (g : G) • α ((1 : G) : G ⧸ H) := by
      simpa using α.map_smul g (((1 : G) : G ⧸ H))
    -- Substitute the prescribed value of `α(eH)` and simplify the quotient action.
    _ = ((g * γ : G) : G ⧸ K) := by
      simp [hα]

/-- Evaluating a `G`-equivariant map `G ⧸ H → G ⧸ K` at the identity
coset gives an `H`-fixed point of `G ⧸ K`. -/
theorem quotient_mulActionHom_apply_one_mem_fixedPoints (α : G ⧸ H →[G] G ⧸ K) :
    α ((1 : G) : G ⧸ H) ∈ MulAction.fixedPoints H (G ⧸ K) := by
  rw [MulAction.mem_fixedPoints]
  intro h
  -- The identity coset of `G ⧸ H` is fixed by every element of `H`.
  have hh : (h : G) • ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) := by
    simpa using
      (QuotientGroup.eq.mpr (show ((h : G)⁻¹ * 1) ∈ H by
        simp [H.inv_mem h.2]) : ((h : G) : G ⧸ H) = ((1 : G) : G ⧸ H))
  -- Transport that fixed-point relation across the equivariant map `α`.
  calc
    (h : G) • α ((1 : G) : G ⧸ H) = α ((h : G) • ((1 : G) : G ⧸ H)) := by
      symm
      simpa using α.map_smul (h : G) (((1 : G) : G ⧸ H))
    _ = α ((1 : G) : G ⧸ H) := by
      simp [hh]

/-- If a `G`-equivariant map `G ⧸ H → G ⧸ K` sends `eH` to `γK`, then
`γ⁻¹ H γ` is contained in `K`. -/
-- Proof sketch: `α(eH)` is `H`-fixed by `quotient_mulActionHom_apply_one_mem_fixedPoints`.
-- Instantiating the fixed-point condition on the representative `γK` at `h⁻¹ ∈ H` yields
-- `(h⁻¹ * γ)K = γK`, and rewriting equality of left cosets gives `γ⁻¹ * h * γ ∈ K`.
theorem subgroup_map_conj_inv_le_of_quotient_mulActionHom_apply_one
    (α : G ⧸ H →[G] G ⧸ K) (γ : G)
    (hα : α ((1 : G) : G ⧸ H) = (γ : G ⧸ K)) :
    MulAut.conj γ⁻¹ • H ≤ K := by
  -- Replace `α(eH)` by `γK` in the fixed-point statement coming from equivariance.
  have hfixed : (γ : G ⧸ K) ∈ MulAction.fixedPoints H (G ⧸ K) := by
    simpa [hα] using quotient_mulActionHom_apply_one_mem_fixedPoints α
  rw [Subgroup.pointwise_smul_def]
  rintro _ ⟨h, hh, rfl⟩
  -- Apply fixedness to `h⁻¹ ∈ H` so that the resulting coset equality reads `(h⁻¹ * γ)K = γK`.
  have hq : (((h⁻¹ : G) * γ : G) : G ⧸ K) = (γ : G ⧸ K) := by
    exact MulAction.mem_fixedPoints.1 hfixed ⟨h⁻¹, H.inv_mem hh⟩
  -- Convert equality of left cosets into the desired conjugacy membership statement.
  simpa [MulAut.conj_apply, mul_assoc] using
    (show γ⁻¹ * h * γ ∈ K by
      simpa [mul_assoc] using (QuotientGroup.eq.mp hq))

namespace Subgroup

/-- A coset `γK` is `H`-fixed in `G ⧸ K` exactly when `γ⁻¹ H γ ≤ K`. -/
-- Proof sketch: rewrite the fixed-coset condition as `(h * γ)K = γK` for every `h ∈ H`, then use
-- the quotient-group criterion for equality of left cosets to identify this with
-- `γ⁻¹ * h * γ ∈ K`.
theorem mem_fixedPoints_iff_conj_le (H K : Subgroup G) (γ : G) :
    ((γ : G ⧸ K) ∈ MulAction.fixedPoints H (G ⧸ K)) ↔
      MulAut.conj γ⁻¹ • H ≤ K := by
  rw [MulAction.mem_fixedPoints]
  constructor
  · intro h
    rw [Subgroup.pointwise_smul_def]
    rintro _ ⟨h', hh', rfl⟩
    have hq : (((h'⁻¹ : G) * γ : G) : G ⧸ K) = (γ : G ⧸ K) := by
      exact h ⟨h'⁻¹, H.inv_mem hh'⟩
    simpa [MulAut.conj_apply, mul_assoc] using
      (show γ⁻¹ * h' * γ ∈ K by
        simpa [mul_assoc] using (QuotientGroup.eq.mp hq))
  · intro h h'
    rw [Subgroup.pointwise_smul_def] at h
    change (((h' : G) * γ : G) : G ⧸ K) = (γ : G ⧸ K)
    apply QuotientGroup.eq.mpr
    have hk : MulAut.conj γ⁻¹ ((h' : G)⁻¹) ∈ K :=
      h ⟨(h' : G)⁻¹, H.inv_mem h'.2, rfl⟩
    simpa [MulAut.conj_apply, mul_assoc] using hk

/-- Quotient maps induced by subgroup inclusions commute with the
ambient `G`-action on quotient sets. -/
theorem quotientMapOfLE_smul {H L : Subgroup G} (h : H ≤ L) (g : G) (q : G ⧸ H) :
    Subgroup.quotientMapOfLE h (g • q) = g • Subgroup.quotientMapOfLE h q := by
  -- Check the formula on representatives, where both sides are definitional.
  refine Quotient.inductionOn' q ?_
  intro a
  rfl

end Subgroup

namespace MulAction

variable {X : Type*} [MulAction G X]

/-- The stabilizer of an `H`-fixed point contains `H`. -/
theorem le_stabilizer_of_fixedPoint (x : fixedPoints H X) :
    H ≤ stabilizer G (x : X) := by
  intro h hh
  rw [mem_stabilizer_iff]
  exact (mem_fixedPoints.mp x.2) ⟨h, hh⟩

/-- The orbit map on `G ⧸ H` determined by an `H`-fixed point `x` sends `gH` to `g • x`.
It factors through the quotient by the stabilizer of `x`. -/
def fixedPointsOrbitMap (x : fixedPoints H X) : G ⧸ H → X :=
  fun q ↦ ofQuotientStabilizer G (x : X)
    (Subgroup.quotientMapOfLE (le_stabilizer_of_fixedPoint x) q)

/-- At the coset represented by `g`, the orbit map attached to `x` has value `g • x`. -/
theorem fixedPointsOrbitMap_apply_mk (x : fixedPoints H X) (g : G) :
    fixedPointsOrbitMap x (g : G ⧸ H) = g • (x : X) := by
  simp [fixedPointsOrbitMap, Subgroup.quotientMapOfLE_apply_mk, ofQuotientStabilizer_mk]

/-- The orbit map attached to an `H`-fixed point is `G`-equivariant, since both
the inclusion-induced quotient map and the map from the stabilizer quotient are equivariant. -/
theorem fixedPointsOrbitMap_map_smul (x : fixedPoints H X) (g : G) (q : G ⧸ H) :
    fixedPointsOrbitMap x (g • q) = g • fixedPointsOrbitMap x q := by
  unfold fixedPointsOrbitMap
  rw [Subgroup.quotientMapOfLE_smul]
  exact ofQuotientStabilizer_smul G (x : X) g
    (Subgroup.quotientMapOfLE (le_stabilizer_of_fixedPoint x) q)

/-- The orbit map attached to an `H`-fixed point sends the identity coset to that point. -/
theorem fixedPointsOrbitMap_apply_one (x : fixedPoints H X) :
    fixedPointsOrbitMap x ((1 : G) : G ⧸ H) = (x : X) := by
  simpa using fixedPointsOrbitMap_apply_mk x (1 : G)

end MulAction

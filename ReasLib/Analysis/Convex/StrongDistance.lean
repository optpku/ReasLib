/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InnerProductSpace.EuclideanSpace
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.MkIffOfInductiveProp

/-!
# Strong distance functions

A strong distance function on a real Euclidean coordinate space is convex,
vanishes at the origin, and dominates a fixed positive multiple of the
coordinate ℓ₁ norm. The coordinate ℓ₁ norm itself is an instance. The lower
bound forces the origin to be the unique zero and gives divergence to
`+∞` along the cocompact filter, also after positive scaling.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear
  Programming*, Chapter 10.
-/

public section

open Filter

variable {m : ℕ}

/-- A strong distance function on real Euclidean space is convex, vanishes at zero, and is
bounded below everywhere by a fixed positive multiple of the coordinate `ℓ₁` norm. -/
@[mk_iff isStrongDistanceFunction_iff]
class IsStrongDistanceFunction (h : EuclideanSpace ℝ (Fin m) → ℝ) : Prop where
  convexOn_univ : ConvexOn ℝ Set.univ h
  map_zero : h 0 = 0
  exists_pos_le_mul_l1Norm :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c : EuclideanSpace ℝ (Fin m), δ * EuclideanSpace.l1Norm c ≤ h c

/-- A kernel is a strong distance function exactly when it is convex, vanishes at zero, and
uniformly dominates a positive multiple of the coordinate `ℓ₁` norm. -/
add_decl_doc isStrongDistanceFunction_iff

namespace IsStrongDistanceFunction

/-- The coordinate `ℓ₁` norm is a strong distance function, with lower-bound constant one. -/
instance l1Norm : IsStrongDistanceFunction (EuclideanSpace.l1Norm :
    EuclideanSpace ℝ (Fin m) → ℝ) where
  convexOn_univ := convexOn_univ_euclidean_l1_norm
  map_zero := by simp [EuclideanSpace.l1Norm_eq_sum_abs]
  exists_pos_le_mul_l1Norm := ⟨1, zero_lt_one, fun c ↦ by rw [one_mul]⟩

/-- A strong distance function vanishes at the origin. -/
theorem apply_zero (h : EuclideanSpace ℝ (Fin m) → ℝ) [hh : IsStrongDistanceFunction h] :
    h 0 = 0 :=
  hh.map_zero

/-- A strong distance function dominates a positive multiple of the coordinate `ℓ₁` norm
uniformly on its domain. -/
theorem exists_pos_mul_l1Norm_le (h : EuclideanSpace ℝ (Fin m) → ℝ)
    [hh : IsStrongDistanceFunction h] :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c : EuclideanSpace ℝ (Fin m), δ * EuclideanSpace.l1Norm c ≤ h c :=
  hh.exists_pos_le_mul_l1Norm

/-- A strong distance function vanishes exactly at the origin, by its uniform positive
lower bound in terms of the coordinate `ℓ₁` norm. -/
theorem apply_eq_zero_iff (h : EuclideanSpace ℝ (Fin m) → ℝ)
    [IsStrongDistanceFunction h] {c : EuclideanSpace ℝ (Fin m)} : h c = 0 ↔ c = 0 := by
  constructor
  · intro hc
    obtain ⟨δ, hδ, hbound⟩ := exists_pos_mul_l1Norm_le h
    have hscaled : δ * EuclideanSpace.l1Norm c ≤ δ * 0 := by
      simpa only [hc, mul_zero] using hbound c
    have hnorm : ‖c‖ ≤ 0 :=
      (EuclideanSpace.norm_le_l1Seminorm c).trans (le_of_mul_le_mul_left hscaled hδ)
    exact norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg c))
  · rintro rfl
    exact apply_zero h

/-- A strong distance function tends to `+∞` along the cocompact filter on real Euclidean space. -/
theorem tendsto_atTop (h : EuclideanSpace ℝ (Fin m) → ℝ) [IsStrongDistanceFunction h] :
    Tendsto h (cocompact (EuclideanSpace ℝ (Fin m))) Filter.atTop := by
  obtain ⟨δ, hδ, hbound⟩ := exists_pos_mul_l1Norm_le h
  have hscaled :
      Tendsto (fun c : EuclideanSpace ℝ (Fin m) ↦ δ * EuclideanSpace.l1Norm c)
        (cocompact (EuclideanSpace ℝ (Fin m))) Filter.atTop :=
    Tendsto.const_mul_atTop hδ EuclideanSpace.tendsto_l1Norm_cocompact_atTop
  exact Filter.tendsto_atTop_mono hbound hscaled

/-- Multiplying a strong distance function by any real weight preserves its vanishing at zero. -/
theorem mul_apply_zero (h : EuclideanSpace ℝ (Fin m) → ℝ) [IsStrongDistanceFunction h]
    (σ : ℝ) : (fun c : EuclideanSpace ℝ (Fin m) ↦ σ * h c) 0 = 0 := by
  simp [apply_zero h]

/-- Multiplying a strong distance function by a positive real weight preserves its divergence
to `+∞` along the cocompact filter. -/
theorem mul_tendsto_atTop (h : EuclideanSpace ℝ (Fin m) → ℝ) [IsStrongDistanceFunction h]
    (σ : ℝ) (hσ : 0 < σ) :
    Tendsto (fun c : EuclideanSpace ℝ (Fin m) ↦ σ * h c)
      (cocompact (EuclideanSpace ℝ (Fin m))) Filter.atTop :=
  Tendsto.const_mul_atTop hσ (tendsto_atTop h)

end IsStrongDistanceFunction

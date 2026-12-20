/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.EReal.Inv
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Semicontinuity.Defs
public import ReasLib.Analysis.Calculus.Subdifferential.Frechet.InnerProduct.EReal
public import ReasLib.Analysis.Convex.ProperFunction
import Mathlib.Topology.NhdsWithin

/-!
# Liminf criterion for Fréchet subgradients

In a real inner-product space, a vector is a Fréchet subgradient of an
extended-real function at a finite base value exactly when the following
liminf is nonnegative. Subtract the base value and the inner product with
the displacement, divide by the norm of the displacement, and take the
liminf in the punctured neighborhood of the base point.

For a proper lower semicontinuous objective on Euclidean space, properness
excludes negative infinity, so the base-value condition is membership in
the effective domain.
-/

open Filter
open scoped RealInnerProductSpace Topology

/-- An `EReal` liminf is nonnegative exactly when each negative
real number is an eventual lower bound. -/
private lemma Filter.zeroLeLiminf_iff_eventuallyRealLowerBounds {α : Type*}
    (along : Filter α) (error : α → EReal) :
    0 ≤ Filter.liminf error along ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ point in along, ((-ε : ℝ) : EReal) ≤ error point := by
  rw [Filter.le_liminf_iff']
  constructor
  · -- Each negative real threshold is also below zero in `EReal`.
    intro lower ε hε
    exact lower _ (EReal.coe_neg'.2 (neg_lt_zero.mpr hε))
  · -- A real threshold strictly between the given threshold and zero suffices.
    intro lower threshold hthreshold
    obtain ⟨realBound, hbetween, hnegative⟩ := EReal.lt_iff_exists_real_btwn.mp hthreshold
    have eventualBound := lower (-realBound) (neg_pos.mpr (EReal.coe_neg'.1 hnegative))
    simp only [neg_neg] at eventualBound
    exact eventualBound.mono fun _ hbound ↦ hbetween.le.trans hbound

/-- A lower bound on a normalized error is equivalent to an
affine lower bound before normalization, provided the base value is finite and the scale is positive. -/
private lemma EReal.leNormalizedError_iff_affineSupport
    {value base : EReal} {linear threshold scale : ℝ}
    (hbot : base ≠ ⊥) (htop : base ≠ ⊤) (hscale : 0 < scale) :
    (threshold : EReal) ≤ (value - base - (linear : EReal)) / (scale : EReal) ↔
      base + (↑(linear + threshold * scale) : EReal) ≤ value := by
  -- Clear the positive scale and move the finite subtrahends to the left.
  calc
    _ ↔ (threshold : EReal) * (scale : EReal) ≤ value - base - (linear : EReal) :=
      EReal.le_div_iff_mul_le (EReal.coe_pos.mpr hscale) (EReal.coe_ne_top scale)
    _ ↔ (threshold : EReal) * (scale : EReal) + (linear : EReal) ≤ value - base :=
      EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot linear)) (.inl (EReal.coe_ne_top linear))
    _ ↔ ((threshold : EReal) * (scale : EReal) + (linear : EReal)) + base ≤ value :=
      EReal.le_sub_iff_add_le (.inl hbot) (.inl htop)
    _ ↔ _ := by
      rw [← EReal.coe_mul, ← EReal.coe_add, add_comm (threshold * scale) linear, add_comm _ base]

/-- Eventual affine support at `x` is equivalent to the
corresponding eventual lower bound on the normalized error away from `x` when
`σ x` is finite. -/
private lemma Subdifferential.eventuallyAffineSupport_iff_eventuallyNormalizedError
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {σ : E → EReal} {x v : E} {ε : ℝ} (hbot : σ x ≠ ⊥) (htop : σ x < ⊤) :
    (∀ᶠ y in 𝓝 x, σ x + (↑(⟪v, y - x⟫ - ε * ‖y - x‖) : EReal) ≤ σ y) ↔
      ∀ᶠ y in 𝓝[≠] x, ((-ε : ℝ) : EReal) ≤
        (σ y - σ x - (⟪v, y - x⟫ : EReal)) / (‖y - x‖ : EReal) := by
  -- The affine inequality holds at the center, so it suffices to check it off-center.
  have center : σ x + (↑(⟪v, x - x⟫ - ε * ‖x - x‖) : EReal) ≤ σ x := by
    simp only [sub_self, inner_zero_right, norm_zero, mul_zero, EReal.coe_zero,
      add_zero, le_refl]
  rw [← nhdsNE_sup_pure x, eventually_sup, eventually_pure, and_iff_left center]
  -- Off-center the norm is positive, so the pointwise normalization preserves the bound.
  have punctured : ∀ᶠ y in 𝓝[≠] x, y ≠ x := eventually_mem_nhdsWithin
  have normalize (y : E) (hy : y ≠ x) :
      ((-ε : ℝ) : EReal) ≤ (σ y - σ x - (⟪v, y - x⟫ : EReal)) / (‖y - x‖ : EReal) ↔
        σ x + (↑(⟪v, y - x⟫ - ε * ‖y - x‖) : EReal) ≤ σ y := by
    rw [sub_eq_add_neg ⟪v, y - x⟫ (ε * ‖y - x‖), ← neg_mul]
    exact EReal.leNormalizedError_iff_affineSupport hbot htop.ne
      (norm_pos_iff.mpr (sub_ne_zero.mpr hy))
  exact ⟨fun support ↦ (punctured.and support).mono fun y ⟨hy, hs⟩ ↦ (normalize y hy).mpr hs,
    fun lower ↦ (punctured.and lower).mono fun y ⟨hy, hn⟩ ↦ (normalize y hy).mp hn⟩

/-- A vector belongs to the Fréchet subdifferential at `x` exactly when `σ x` is finite
and the normalized error has nonnegative liminf in the punctured neighborhood of `x`. -/
public theorem Subdifferential.mem_frechet_iff_ne_bot_and_liminf
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {σ : E → EReal} {x v : E} :
    v ∈ Subdifferential.frechet σ x ↔ σ x ≠ ⊥ ∧ σ x < ⊤ ∧
      0 ≤ Filter.liminf
        (fun y ↦ (σ y - σ x - (⟪v, y - x⟫ : EReal)) / (‖y - x‖ : EReal)) (𝓝[≠] x) := by
  rw [Subdifferential.mem_frechet_iff, Filter.zeroLeLiminf_iff_eventuallyRealLowerBounds]
  -- Convert the bounds at every positive error tolerance in both directions.
  constructor
  · rintro ⟨hbot, htop, support⟩
    exact ⟨hbot, htop, fun ε hε ↦
      (Subdifferential.eventuallyAffineSupport_iff_eventuallyNormalizedError hbot htop).mp
        (support ε hε)⟩
  · rintro ⟨hbot, htop, lower⟩
    exact ⟨hbot, htop, fun ε hε ↦
      (Subdifferential.eventuallyAffineSupport_iff_eventuallyNormalizedError hbot htop).mpr
        (lower ε hε)⟩

/-- For a proper lower semicontinuous objective on Euclidean space, Fréchet subdifferential
membership is characterized by a base value below `⊤` and a nonnegative liminf of the
normalized error in the punctured neighborhood of `x`. The subdifferential is empty
outside the effective domain. -/
public theorem Subdifferential.mem_frechet_iff_liminf {d : ℕ}
    (σ : EuclideanSpace ℝ (Fin d) → EReal)
    (hProper : IsProperExtendedRealFunction σ) (hLsc : LowerSemicontinuous σ)
    (x v : EuclideanSpace ℝ (Fin d)) :
    v ∈ Subdifferential.frechet σ x ↔ σ x < ⊤ ∧
      0 ≤ Filter.liminf
        (fun y ↦ (σ y - σ x - (⟪v, y - x⟫ : EReal)) / (‖y - x‖ : EReal)) (𝓝[≠] x) := by
  -- Properness rules out the bottom value at the base point.
  rw [Subdifferential.mem_frechet_iff_ne_bot_and_liminf, and_iff_right (hProper.ne_bot x)]

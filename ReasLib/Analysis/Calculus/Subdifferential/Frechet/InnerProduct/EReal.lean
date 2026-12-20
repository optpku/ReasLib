/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Topology.Order.Real
public import Mathlib.Topology.Semicontinuity.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith

/-!
# Fréchet subgradients of extended-real objectives

`Subdifferential.frechet` gives the vectors whose inner product with
`y - x` provides local affine lower support up to an arbitrarily small
multiple of `‖y - x‖`. Membership requires a finite objective value at
`x`. The module proves closedness and convexity of each subdifferential
for proper lower semicontinuous objectives.
-/

open Filter
open scoped RealInnerProductSpace Topology

universe u

namespace Subdifferential

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Fréchet subdifferential consists of vectors giving first-order lower support
up to an arbitrarily small linear error. It is empty at nonfinite values. -/
@[expose] public def frechet (σ : E → EReal) (x : E) : Set E :=
  {v | σ x ≠ ⊥ ∧ σ x < ⊤ ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝 x,
      σ x + ((⟪v, y - x⟫ - ε * ‖y - x‖ : ℝ) : EReal) ≤ σ y}

/-- Membership in the Fréchet subdifferential is eventual affine lower support
with arbitrarily small linear error at a finite point. -/
public theorem mem_frechet_iff {σ : E → EReal} {x v : E} :
    v ∈ frechet σ x ↔ σ x ≠ ⊥ ∧ σ x < ⊤ ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝 x,
        σ x + ((⟪v, y - x⟫ - ε * ‖y - x‖ : ℝ) : EReal) ≤ σ y := by
  -- Membership in the defining set gives the lower-support predicate unchanged.
  rfl

/-- Perturbing the slope by at most `δ` costs at most `δ * ‖z‖` in the real
affine support bound at displacement `z`. -/
private lemma affineSupport_le_of_dist_le {u w z : E} {η δ : ℝ} (hDist : dist u w ≤ δ) :
    ⟪u, z⟫ - (η + δ) * ‖z‖ ≤ ⟪w, z⟫ - η * ‖z‖ := by
  -- Bound the inner product of the difference using the distance estimate.
  have hNorm : ‖u - w‖ ≤ δ := by
    simpa only [dist_eq_norm] using hDist
  have hInner := (real_inner_le_norm (u - w) z).trans
    (mul_le_mul_of_nonneg_right hNorm (norm_nonneg z))
  rw [inner_sub_left] at hInner
  rw [add_mul]
  linarith only [hInner]

/-- For a proper lower semicontinuous objective, the Fréchet subdifferential at each
point is closed. -/
public theorem isClosed_frechet {σ : E → EReal} {x : E}
    (_hProper : (∀ y, σ y ≠ ⊥) ∧ ∃ y, σ y < ⊤)
    (_hLsc : LowerSemicontinuous σ) : IsClosed (frechet σ x) := by
  refine isClosed_of_closure_subset ?_
  intro subgradient hClosure
  -- Any member of the fiber gives finiteness at its common base point.
  have hApprox := Metric.mem_closure_iff.mp hClosure
  obtain ⟨_, hMember, _⟩ := hApprox 1 zero_lt_one
  obtain ⟨hBot, hTop, _⟩ := mem_frechet_iff.mp hMember
  refine mem_frechet_iff.mpr ⟨hBot, hTop, ?_⟩
  intro ε hε
  -- Spend half the tolerance on a nearby slope and half on its support error.
  have hHalf := half_pos hε
  obtain ⟨slope, hSlope, hDist⟩ := hApprox (ε / 2) hHalf
  refine ((mem_frechet_iff.mp hSlope).2.2 (ε / 2) hHalf).mono ?_
  intro point hSupport
  have hBound := affineSupport_le_of_dist_le (z := point - x) (η := ε / 2) hDist.le
  rw [add_halves] at hBound
  exact (add_le_add_right (EReal.coe_le_coe hBound) (σ x)).trans hSupport

/-- At a fixed displacement, the slopes satisfying the affine support bound form a
convex set. -/
private lemma convexAffineSupport (base value : EReal) (z : E) (error : ℝ) :
    Convex ℝ {u : E | base + ((⟪u, z⟫ - error : ℝ) : EReal) ≤ value} := by
  -- The scalar constraint is a lower set; pull it back along the inner-product functional.
  have hLower : IsLowerSet {t : ℝ | base + ((t - error : ℝ) : EReal) ≤ value} := by
    intro upper lower hle hUpper
    exact (add_le_add_right (EReal.coe_le_coe (sub_le_sub_right hle error)) base).trans hUpper
  have hConvex : Convex ℝ {t : ℝ | base + ((t - error : ℝ) : EReal) ≤ value} :=
    hLower.ordConnected.convex
  have hPreimage := hConvex.linear_preimage (innerₛₗ ℝ z)
  change Convex ℝ {u : E | base + ((innerₛₗ ℝ z u - error : ℝ) : EReal) ≤ value} at hPreimage
  simpa only [innerₛₗ_apply_apply, real_inner_comm z] using hPreimage

/-- For a proper lower semicontinuous objective, the Fréchet subdifferential at each
point is convex. -/
public theorem convex_frechet {σ : E → EReal} {x : E}
    (_hProper : (∀ y, σ y ≠ ⊥) ∧ ∃ y, σ y < ⊤)
    (_hLsc : LowerSemicontinuous σ) : Convex ℝ (frechet σ x) := by
  refine convex_iff_add_mem.mpr ?_
  intro u hu w hw a b ha hb hab
  obtain ⟨hBot, hTop, hSupportU⟩ := mem_frechet_iff.mp hu
  refine mem_frechet_iff.mpr ⟨hBot, hTop, ?_⟩
  intro ε hε
  -- Intersect the two support neighborhoods and combine slopes pointwise.
  refine ((hSupportU ε hε).and ((mem_frechet_iff.mp hw).2.2 ε hε)).mono ?_
  rintro point ⟨hU, hW⟩
  exact convex_iff_add_mem.mp (convexAffineSupport (σ x) (σ point) (point - x)
    (ε * ‖point - x‖)) hU hW ha hb hab

end Subdifferential

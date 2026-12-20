/-
Copyright (c) 2026 Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma
Project repository: https://github.com/optpku/ReasLib
-/

/- Subdifferential API; see docs/subdifferential.md for representation and topology conventions. -/
module
public import ReasLib.Analysis.Convex.StrongDualSubdifferential
public import Mathlib.Analysis.InnerProductSpace.Dual

import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith

/-!
# Vector subdifferentials in real inner product spaces

The Riesz map represents continuous-dual subgradients by vectors. For a
real-valued function, these vectors define global affine supports through the
inner product. The finite-value version for extended-real functions also
requires the base point to lie in the finite domain.

At a finite global minimizer the zero vector is a subgradient. When a global
minimum is attained above negative infinity, the value gap at a point with a
finite-value subgradient is bounded by its norm times the distance to the set
of minimizers. The module also identifies the norms of affine supporting vectors
at zero with the norm image of the vector subdifferential.
-/

@[expose] public section

universe u


section

open InnerProductSpace (toDualMap)

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The vector subdifferential in a real inner product space is the inverse image of the
continuous-dual subdifferential along the Riesz map. -/
abbrev innerProductSubdifferential (f : E → EReal) (x : E) : Set E :=
  (toDualMap ℝ E) ⁻¹' strongDualSubdifferential f x

/-- A vector belongs to the vector subdifferential exactly when its Riesz functional belongs
to the continuous-dual subdifferential. -/
@[simp] theorem mem_innerProductSubdifferential_iff
    {f : E → EReal} {x z : E} :
    z ∈ innerProductSubdifferential f x ↔
      toDualMap ℝ E z ∈ strongDualSubdifferential f x :=
  Iff.rfl

/-- The vector subdifferential of a real-valued function is the vector subdifferential of
its pointwise coercion to the extended reals. -/
abbrev innerProductSubdifferentialAt (f : E → ℝ) (x : E) : Set E :=
  innerProductSubdifferential (fun y ↦ (f y : EReal)) x

/-- A vector belongs to the subdifferential of a real-valued function exactly when its
Riesz functional belongs to the continuous-dual subdifferential of that function. -/
@[simp] theorem mem_innerProductSubdifferentialAt_iff
    {f : E → ℝ} {x z : E} :
    z ∈ innerProductSubdifferentialAt f x ↔
      toDualMap ℝ E z ∈ subdifferentialAt f x :=
  mem_innerProductSubdifferential_iff

open scoped RealInnerProductSpace

/-- A vector is a subgradient of a real-valued function at `x` exactly when its affine
support at `x` is a global lower bound for the function. -/
theorem mem_innerProductSubdifferentialAt_iff_affine_support
    {f : E → ℝ} {x v : E} :
    v ∈ innerProductSubdifferentialAt f x ↔ ∀ y, f y ≥ f x + ⟪v, y - x⟫ := by
  rw [mem_innerProductSubdifferentialAt_iff, mem_strongDualSubdifferential,
    mem_subdifferential, is_subgradient_at_coe_iff]
  simp only [ContinuousLinearMap.coe_coe, InnerProductSpace.toDualMap_apply_apply]

/-- The set of attained norms of vectors whose Riesz functionals give global affine supports
to `h` at zero. -/
def subgradientNormsAtZero (h : E → ℝ) : Set ℝ :=
  {t | ∃ v : E, (∀ y : E, h y ≥ h 0 + inner ℝ v y) ∧ ‖v‖ = t}

/-- A real number belongs to the attained norm set exactly when it is the norm of a vector
giving a global affine support to `h` at zero. -/
theorem mem_subgradientNormsAtZero_iff (h : E → ℝ) (t : ℝ) :
    t ∈ subgradientNormsAtZero h ↔
      ∃ v : E, (∀ y : E, h y ≥ h 0 + inner ℝ v y) ∧ ‖v‖ = t :=
  Iff.rfl

/-- The attained norms of affine supports at zero form the norm image of the vector
subdifferential at zero. -/
theorem subgradientNormsAtZero_eq_image (h : E → ℝ) :
    subgradientNormsAtZero h = (fun v : E ↦ ‖v‖) '' innerProductSubdifferentialAt h 0 := by
  ext t
  simp only [mem_subgradientNormsAtZero_iff, Set.mem_image,
    mem_innerProductSubdifferentialAt_iff_affine_support, sub_zero]

/-- The convex subdifferential consists of global affine supports at a finite function value. -/
def finiteInnerProductSubdifferential (f : E → EReal) (point : E) : Set E :=
  {v | ⊥ < f point ∧ f point < ⊤ ∧
    ∀ y, f point + (⟪v, y - point⟫ : EReal) ≤ f y}

/-- Membership in the convex subdifferential is characterized by finiteness and the global
affine support inequality. -/
theorem mem_finiteInnerProductSubdifferential_iff {f : E → EReal} {x v : E} :
    v ∈ finiteInnerProductSubdifferential f x ↔
      ⊥ < f x ∧ f x < ⊤ ∧ ∀ y, f x + (⟪v, y - x⟫ : EReal) ≤ f y := by
  -- Set-builder membership exposes the finiteness bounds and affine support directly.
  rfl

/-- A vector belongs to the finite-value subdifferential exactly when the base point is in the
finite domain and the vector belongs to the inner-product subdifferential there. -/
theorem mem_finiteInnerProductSubdiff_iff_domain {f : E → EReal} {x v : E} :
    v ∈ finiteInnerProductSubdifferential f x ↔
      x ∈ finite_domain f ∧ v ∈ innerProductSubdifferential f x := by
  rw [mem_finiteInnerProductSubdifferential_iff, mem_innerProductSubdifferential_iff,
    mem_strongDualSubdifferential, mem_subdifferential, is_subgradient_at, mem_finite_domain]
  simp only [mem_effective_domain, ← bot_lt_iff_ne_bot, ContinuousLinearMap.coe_coe,
    InnerProductSpace.toDualMap_apply_apply]
  constructor
  · rintro ⟨hBot, hTop, hSupport⟩
    exact ⟨⟨hTop, hBot⟩, hTop, hSupport⟩
  · rintro ⟨⟨hTop, hBot⟩, _, hSupport⟩
    exact ⟨hBot, hTop, hSupport⟩

/-- Zero belongs to the finite-value vector subdifferential at a finite global minimizer. -/
theorem zero_mem_finiteInnerProductSubdifferential_of_isMinOn {f : E → EReal} {x₀ : E} (hMin : IsMinOn f Set.univ x₀)
    (hBot : ⊥ < f x₀) (hTop : f x₀ < ⊤) : 0 ∈ finiteInnerProductSubdifferential f x₀ := by
  -- The affine support with zero slope is exactly the global minimum bound.
  refine mem_finiteInnerProductSubdifferential_iff.mpr ⟨hBot, hTop, fun y ↦ ?_⟩
  simpa only [inner_zero_left, EReal.coe_zero, add_zero] using isMinOn_univ_iff.mp hMin y

/-- If the global minimum is above `⊥`, the value gap at a point with a finite-value
subgradient is bounded by its norm times the distance to the set of global minimizers. -/
theorem value_gap_le_norm_mul_infDist_minimizers {f : E → EReal} {x₀ x v : E} (hMin : IsMinOn f Set.univ x₀)
    (hBot : ⊥ < f x₀) (hv : v ∈ finiteInnerProductSubdifferential f x) :
    (f x).toReal - (f x₀).toReal ≤ ‖v‖ * Metric.infDist x {y | IsMinOn f Set.univ y} := by
  -- Compare the affine support at `x` to the minimum at each minimizer.
  obtain ⟨hxBot, hxTop, hSupport⟩ := mem_finiteInnerProductSubdifferential_iff.mp hv
  have hxCast := EReal.coe_toReal hxTop.ne hxBot.ne'
  have hBaseCast := EReal.coe_toReal ((isMinOn_univ_iff.mp hMin x).trans_lt hxTop).ne hBot.ne'
  have hPointwise (y : E) (hy : IsMinOn f Set.univ y) :
      (f x).toReal - (f x₀).toReal ≤ ‖v‖ * dist x y := by
    have hE := (hSupport y).trans (isMinOn_univ_iff.mp hy x₀)
    rw [← hxCast, ← hBaseCast, ← EReal.coe_add, EReal.coe_le_coe_iff] at hE
    calc
      _ ≤ -⟪v, y - x⟫ := by linarith only [hE]
      _ ≤ ‖v‖ * dist x y := by
        simpa only [inner_neg_left, norm_neg, dist_eq_norm_sub'] using
          real_inner_le_norm (-v) (y - x)
  -- Pass the pointwise bound to the infimum, treating a zero slope separately.
  rcases (norm_nonneg v).eq_or_lt with hnorm | hnorm
  · simpa only [← hnorm, zero_mul] using hPointwise x₀ hMin
  · have hNonempty : {y | IsMinOn f Set.univ y}.Nonempty := ⟨x₀, hMin⟩
    rw [mul_comm, ← div_le_iff₀ hnorm, Metric.le_infDist hNonempty]
    intro y hy
    exact (div_le_iff₀ hnorm).mpr ((hPointwise y hy).trans_eq (mul_comm _ _))

end

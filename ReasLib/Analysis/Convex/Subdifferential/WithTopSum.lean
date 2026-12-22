/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Subdifferential.WithTopLocalization
public import ReasLib.Analysis.Convex.Subdifferential.WithTopInterior
import ReasLib.Analysis.Convex.Sublinear
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted sum rules for extended-real subdifferentials

For two closed convex functions, the subdifferential of their weighted sum at an
interior point of its effective domain is the Minkowski sum of the scaled
subdifferentials. The pointwise formula applies to positive weights. The
restricted-domain operation `weightedAdd` retains the intersection of the
summands' effective domains and gives a formula that also allows zero weights.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*, Chapter 3.
-/

public section

universe u

open Filter Set
open WithTopConvexAnalysis
open scoped Pointwise Topology WithTopConvexAnalysis

section

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {f₁ f₂ : V → WithTop ℝ} {α₁ α₂ : ℝ}

namespace WithTopConvexAnalysis

/-- At strictly positive weights, adding scaled subgradients of the two
summands produces a subgradient of the weighted pointwise sum. -/
lemma weightedSubgradient_mem_subdifferential
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {x g₁ g₂ : V}
    (hg₁ : g₁ ∈ ∂ f₁(x))
    (hg₂ : g₂ ∈ ∂ f₂(x)) :
    α₁ • g₁ + α₂ • g₂ ∈
      ∂ (((α₁ : WithTop ℝ) • f₁ + (α₂ : WithTop ℝ) • f₂))(x) := by
  rw [← weightedAdd_eq_pointwise_of_pos f₁ f₂ hα₁ hα₂]
  rw [mem_subdifferential_iff]
  rw [mem_subdifferential_iff] at hg₁
  rw [mem_subdifferential_iff] at hg₂
  refine ⟨?_, ?_⟩
  · -- The base point is finite for both summands, hence for the weighted sum.
    rw [dom_weightedAdd]
    exact ⟨hg₁.1, hg₂.1⟩
  · intro y hy
    have hx₁ : x ∈ dom f₁ := hg₁.1
    have hx₂ : x ∈ dom f₂ := hg₂.1
    rw [dom_weightedAdd] at hy
    have hy₁ : y ∈ dom f₁ := hy.1
    have hy₂ : y ∈ dom f₂ := hy.2
    have hxdom : x ∈ dom f₁ ∩ dom f₂ := ⟨hx₁, hx₂⟩
    -- Convert the two subgradient inequalities to real inequalities and add them after scaling.
    have hineq₁ : withTopRealPart f₁ y ≥ withTopRealPart f₁ x + inner ℝ g₁ (y - x) := by
      have hcoe :
          (((withTopRealPart f₁ y : ℝ) : WithTop ℝ)) ≥
            (((withTopRealPart f₁ x + inner ℝ g₁ (y - x) : ℝ) : WithTop ℝ)) := by
        calc
          (((withTopRealPart f₁ y : ℝ) : WithTop ℝ))
              = f₁ y := by rw [coe_withTopRealPart hy₁]
          _ ≥ f₁ x + (inner ℝ g₁ (y - x) : WithTop ℝ) := hg₁.2 hy₁
          _ = (((withTopRealPart f₁ x + inner ℝ g₁ (y - x) : ℝ) : WithTop ℝ)) := by
                rw [← coe_withTopRealPart hx₁, WithTop.coe_add]
      exact_mod_cast hcoe
    have hineq₂ : withTopRealPart f₂ y ≥ withTopRealPart f₂ x + inner ℝ g₂ (y - x) := by
      have hcoe :
          (((withTopRealPart f₂ y : ℝ) : WithTop ℝ)) ≥
            (((withTopRealPart f₂ x + inner ℝ g₂ (y - x) : ℝ) : WithTop ℝ)) := by
        calc
          (((withTopRealPart f₂ y : ℝ) : WithTop ℝ))
              = f₂ y := by rw [coe_withTopRealPart hy₂]
          _ ≥ f₂ x + (inner ℝ g₂ (y - x) : WithTop ℝ) := hg₂.2 hy₂
          _ = (((withTopRealPart f₂ x + inner ℝ g₂ (y - x) : ℝ) : WithTop ℝ)) := by
                rw [← coe_withTopRealPart hx₂, WithTop.coe_add]
      exact_mod_cast hcoe
    have hscaled₁ := mul_le_mul_of_nonneg_left hineq₁ hα₁.le
    have hscaled₂ := mul_le_mul_of_nonneg_left hineq₂ hα₂.le
    have hreal :
        α₁ * withTopRealPart f₁ y + α₂ * withTopRealPart f₂ y ≥
          α₁ * withTopRealPart f₁ x + α₂ * withTopRealPart f₂ x +
            inner ℝ (α₁ • g₁ + α₂ • g₂) (y - x) := by
      simpa [inner_add_left, inner_smul_left, mul_add, add_assoc, add_left_comm, add_comm] using
        add_le_add hscaled₁ hscaled₂
    have hcoe :
        ((((α₁ * withTopRealPart f₁ y + α₂ * withTopRealPart f₂ y : ℝ) : WithTop ℝ))) ≥
          ((((α₁ * withTopRealPart f₁ x + α₂ * withTopRealPart f₂ x +
              inner ℝ (α₁ • g₁ + α₂ • g₂) (y - x) : ℝ) : WithTop ℝ))) := by
      exact_mod_cast hreal
    simpa [weightedAdd, hy, hxdom, WithTop.coe_add] using hcoe

/-- The weighted Minkowski sum of the two pointwise subdifferentials is
contained in the subdifferential of the weighted pointwise sum at an interior domain point. -/
lemma weightedSubdifferential_subset
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {x : V} :
    α₁ • ∂ f₁(x) + α₂ • ∂ f₂(x) ⊆
      ∂ (((α₁ : WithTop ℝ) • f₁ + (α₂ : WithTop ℝ) • f₂))(x) := by
  rintro g ⟨u, hu, v, hv, rfl⟩
  -- Expand the Minkowski-sum witness and reuse the pointwise weighted-subgradient lemma.
  rcases hu with ⟨g₁, hg₁, rfl⟩
  rcases hv with ⟨g₂, hg₂, rfl⟩
  exact weightedSubgradient_mem_subdifferential hα₁ hα₂ hg₁ hg₂

variable [CompleteSpace V]

/-- A subgradient of the sum of two positively weighted origin models
splits into positively weighted subgradients of the two summands. -/
private lemma mem_weighted_originModel_sum_of_mem_subdifferential
    {d₁ d₂ : V → ℝ} {g : V}
    (hα₁ : 0 < α₁)
    (hα₂ : 0 < α₂)
    (hzero₁ : d₁ (0 : V) = 0)
    (hzero₂ : d₂ (0 : V) = 0)
    (hhom₁ : ∀ c : ℝ, 0 < c → ∀ p : V, d₁ (c • p) = c * d₁ p)
    (hhom₂ : ∀ c : ℝ, 0 < c → ∀ p : V, d₂ (c • p) = c * d₂ p)
    (hadd₁ : ∀ p q : V, d₁ (p + q) ≤ d₁ p + d₁ q)
    (hadd₂ : ∀ p q : V, d₂ (p + q) ≤ d₂ p + d₂ q)
    (hbound₁ : ∃ B₁ : ℝ, 0 ≤ B₁ ∧ ∀ p : V, ‖p‖ ≤ 1 → |d₁ p| ≤ B₁)
    (hbound₂ : ∃ B₂ : ℝ, 0 ≤ B₂ ∧ ∀ p : V, ‖p‖ ≤ 1 → |d₂ p| ≤ B₂)
    (hg :
      g ∈ ∂ (fun p : V ↦ (((α₁ * d₁ p + α₂ * d₂ p : ℝ) : WithTop ℝ)))(0)) :
    g ∈
      α₁ • ∂ (fun p : V ↦ ((d₁ p : ℝ) : WithTop ℝ))(0) +
        α₂ • ∂ (fun p : V ↦ ((d₂ p : ℝ) : WithTop ℝ))(0) := by
  have hpair :
      ∀ p : V, inner ℝ g p ≤ α₁ * d₁ p + α₂ * d₂ p := by
    simpa only [hzero₁, hzero₂, mul_zero, add_zero, zero_add, sub_zero] using
      (mem_subdifferential_coe_real_iff.mp hg)
  rcases hbound₁ with ⟨B₁, _, hB₁⟩
  rcases hbound₂ with ⟨B₂, _, hB₂⟩
  let ℓ : Module.Dual ℝ V := (InnerProductSpace.toDual ℝ V g).toLinearMap
  obtain ⟨ℓ₁, ℓ₂, hsplit, hle₁, hle₂⟩ :=
    exists_linearSplit_le_sublinearSum
      (p₁ := fun p ↦ α₁ * d₁ p) (p₂ := fun p ↦ α₂ * d₂ p) (g := ℓ)
      (fun c hc p ↦ by rw [hhom₁ c hc p]; ring)
      (fun p q ↦ by simpa only [mul_add] using mul_le_mul_of_nonneg_left (hadd₁ p q) hα₁.le)
      (fun c hc p ↦ by rw [hhom₂ c hc p]; ring)
      (fun p q ↦ by simpa only [mul_add] using mul_le_mul_of_nonneg_left (hadd₂ p q) hα₂.le)
      (fun p ↦ by simpa only [ℓ, ContinuousLinearMap.coe_coe, InnerProductSpace.toDual_apply_apply]
        using hpair p)
  have hℓ₁Ball : ∀ p ∈ Metric.ball (0 : V) 1, ‖ℓ₁ p‖ ≤ α₁ * B₁ := by
    intro p hp
    have hpNorm : ‖p‖ ≤ 1 := le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hp)
    have hpUpper : d₁ p ≤ B₁ := (abs_le.mp (hB₁ p hpNorm)).2
    have hupper : ℓ₁ p ≤ α₁ * B₁ :=
      (hle₁ p).trans (mul_le_mul_of_nonneg_left hpUpper hα₁.le)
    have hnegUpper : -ℓ₁ p ≤ α₁ * B₁ := by
      have hneg : d₁ (-p) ≤ B₁ :=
        (abs_le.mp (hB₁ (-p) (by simpa only [norm_neg] using hpNorm))).2
      rw [← map_neg]
      exact (hle₁ (-p)).trans (mul_le_mul_of_nonneg_left hneg hα₁.le)
    have habs : |ℓ₁ p| ≤ α₁ * B₁ := abs_le.mpr ⟨by linarith, hupper⟩
    simpa [Real.norm_eq_abs] using habs
  have hℓ₂Ball : ∀ p ∈ Metric.ball (0 : V) 1, ‖ℓ₂ p‖ ≤ α₂ * B₂ := by
    intro p hp
    have hpNorm : ‖p‖ ≤ 1 := le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hp)
    have hpUpper : d₂ p ≤ B₂ := (abs_le.mp (hB₂ p hpNorm)).2
    have hupper : ℓ₂ p ≤ α₂ * B₂ :=
      (hle₂ p).trans (mul_le_mul_of_nonneg_left hpUpper hα₂.le)
    have hnegUpper : -ℓ₂ p ≤ α₂ * B₂ := by
      have hneg : d₂ (-p) ≤ B₂ :=
        (abs_le.mp (hB₂ (-p) (by simpa only [norm_neg] using hpNorm))).2
      rw [← map_neg]
      exact (hle₂ (-p)).trans (mul_le_mul_of_nonneg_left hneg hα₂.le)
    have habs : |ℓ₂ p| ≤ α₂ * B₂ := abs_le.mpr ⟨by linarith, hupper⟩
    simpa [Real.norm_eq_abs] using habs
  obtain ⟨C₁, hC₁⟩ := LinearMap.bound_of_ball_bound zero_lt_one (α₁ * B₁) ℓ₁ hℓ₁Ball
  obtain ⟨C₂, hC₂⟩ := LinearMap.bound_of_ball_bound zero_lt_one (α₂ * B₂) ℓ₂ hℓ₂Ball
  let L₁ : V →L[ℝ] ℝ := ℓ₁.mkContinuousOfExistsBound ⟨C₁, hC₁⟩
  let L₂ : V →L[ℝ] ℝ := ℓ₂.mkContinuousOfExistsBound ⟨C₂, hC₂⟩
  let u₁ : V := (InnerProductSpace.toDual ℝ V).symm L₁
  let u₂ : V := (InnerProductSpace.toDual ℝ V).symm L₂
  have hu₁_eq (p : V) : inner ℝ u₁ p = ℓ₁ p :=
    InnerProductSpace.toDual_symm_apply
  have hu₂_eq (p : V) : inner ℝ u₂ p = ℓ₂ p :=
    InnerProductSpace.toDual_symm_apply
  have hsum_pair : ∀ p : V, inner ℝ (u₁ + u₂) p = inner ℝ g p := by
    intro p
    rw [inner_add_left, hu₁_eq, hu₂_eq]
    have hp := DFunLike.congr_fun hsplit p
    simpa only [ℓ, ContinuousLinearMap.coe_coe, InnerProductSpace.toDual_apply_apply,
      LinearMap.add_apply] using hp.symm
  have hsum : u₁ + u₂ = g := by
    apply ext_inner_right ℝ
    intro p
    exact hsum_pair p
  have hu₁_mem :
      u₁ ∈ α₁ • ∂ (fun p : V ↦ ((d₁ p : ℝ) : WithTop ℝ))(0) := by
    let φ₁ : V → WithTop ℝ := fun p ↦ ((d₁ p : ℝ) : WithTop ℝ)
    have hu₁_base :
        u₁ ∈ ∂ (fun p : V ↦ (((α₁ * d₁ p : ℝ) : WithTop ℝ)))(0) := by
      apply mem_subdifferential_coe_real_iff.mpr
      intro p
      simpa only [hzero₁, mul_zero, zero_add, sub_zero, hu₁_eq] using hle₁ p
    have hu₁_scaled :
        u₁ ∈ ∂ (((α₁ : WithTop ℝ) • φ₁))(0) := by
      have hscale : ((α₁ : WithTop ℝ) • φ₁) =
          (fun p : V ↦ ((α₁ * d₁ p : ℝ) : WithTop ℝ)) := by
        funext p
        exact (WithTop.coe_mul (α₁) (d₁ p)).symm
      rw [hscale]
      exact hu₁_base
    rw [subdifferential_pos_smul_eq φ₁ hα₁] at hu₁_scaled
    exact hu₁_scaled
  have hu₂_mem :
      u₂ ∈ α₂ • ∂ (fun p : V ↦ ((d₂ p : ℝ) : WithTop ℝ))(0) := by
    let φ₂ : V → WithTop ℝ := fun p ↦ ((d₂ p : ℝ) : WithTop ℝ)
    have hu₂_base :
        u₂ ∈ ∂ (fun p : V ↦ (((α₂ * d₂ p : ℝ) : WithTop ℝ)))(0) := by
      apply mem_subdifferential_coe_real_iff.mpr
      intro p
      simpa only [hzero₂, mul_zero, zero_add, sub_zero, hu₂_eq] using hle₂ p
    have hu₂_scaled :
        u₂ ∈ ∂ (((α₂ : WithTop ℝ) • φ₂))(0) := by
      have hscale : ((α₂ : WithTop ℝ) • φ₂) =
          (fun p : V ↦ ((α₂ * d₂ p : ℝ) : WithTop ℝ)) := by
        funext p
        exact (WithTop.coe_mul (α₂) (d₂ p)).symm
      rw [hscale]
      exact hu₂_base
    rw [subdifferential_pos_smul_eq φ₂ hα₂] at hu₂_scaled
    exact hu₂_scaled
  exact Set.mem_add.2 ⟨u₁, hu₁_mem, u₂, hu₂_mem, hsum⟩

omit [CompleteSpace V] in
/-- In the doubly-zero branch, the weighted sum has
singleton zero subdifferential at every interior domain point. -/
private lemma subdifferential_weightedAdd_zero_zero_eq_singleton_zero
    {x : V}
    (hx : x ∈ interior (dom (weightedAdd 0 0 f₁ f₂))) :
    ∂ (weightedAdd 0 0 f₁ f₂)(x) = ({(0 : V)} : Set V) := by
  -- Rewrite the zero-weight sum as a `⊤`-extension of the zero function on the common domain.
  have hxInter : x ∈ interior (dom f₁ ∩ dom f₂) := by
    simpa [interior_dom_weightedAdd] using hx
  rw [weightedAdd_zero_zero,
    subdifferential_topExtension_eq_constrainedSubdifferential]
  simpa [interior_dom_weightedAdd] using
    constrainedSubdifferential_zero_eq_singleton (dom f₁ ∩ dom f₂) hxInter

omit [CompleteSpace V] in
/-- In the zero-left positive-right branch, the subdifferential is the constrained subdifferential of the surviving scaled summand. -/
private lemma subdifferential_weightedAdd_zero_left_eq_constrained
    (f₁ f₂ : V → WithTop ℝ)
    (hα₂ : 0 < α₂) {x : V} :
    ∂ (weightedAdd 0 α₂ f₁ f₂)(x) =
      ∂[dom f₁] (((α₂ : WithTop ℝ) • f₂))(x) := by
  rw [weightedAdd_zero_left f₁ f₂ hα₂,
    subdifferential_topExtension_eq_constrainedSubdifferential]

omit [CompleteSpace V] in
/-- In the positive-left zero-right branch, the subdifferential is the constrained subdifferential of the surviving scaled summand. -/
private lemma subdifferential_weightedAdd_zero_right_eq_constrained
    (f₁ f₂ : V → WithTop ℝ)
    (hα₁ : 0 < α₁) {x : V} :
    ∂ (weightedAdd α₁ 0 f₁ f₂)(x) =
      ∂[dom f₂] (((α₁ : WithTop ℝ) • f₁))(x) := by
  rw [weightedAdd_zero_right f₁ f₂ hα₁,
    subdifferential_topExtension_eq_constrainedSubdifferential]

/-- At an interior point of the effective domain, each subgradient of a strictly positive
pointwise weighted sum of closed convex functions splits as a weighted sum of subgradients. -/
private lemma weighted_subdifferential_reverse_subset_of_pos
    (hf₁ : ClosedConvexFunction f₁)
    (hf₂ : ClosedConvexFunction f₂)
    (hα₁ : 0 < α₁)
    (hα₂ : 0 < α₂)
    {x : V}
    (hx : x ∈ interior (dom ((α₁ : WithTop ℝ) • f₁ + (α₂ : WithTop ℝ) • f₂))) :
    ∂ (((α₁ : WithTop ℝ) • f₁ + (α₂ : WithTop ℝ) • f₂))(x) ⊆
      α₁ • ∂ f₁(x) + α₂ • ∂ f₂(x) := by
  have hxInter : x ∈ interior (dom f₁) ∩ interior (dom f₂) := by
    rw [interior_effectiveDomain_nonneg_weighted_add_eq_of_pos hα₁ hα₂] at hx
    exact hx
  rcases exists_directionalSlope_of_mem_interior hf₁ hxInter.1 with
    ⟨d₁, hdom₁, hsec₁⟩
  rcases exists_directionalSlope_of_mem_interior hf₂ hxInter.2 with
    ⟨d₂, hdom₂, hsec₂⟩
  rcases directionalSlope_isSublinear hf₁ hxInter.1 hdom₁ hsec₁ with
    ⟨hzero₁, hhom₁, hadd₁⟩
  rcases directionalSlope_isSublinear hf₂ hxInter.2 hdom₂ hsec₂ with
    ⟨hzero₂, hhom₂, hadd₂⟩
  have hbound₁ :
      ∃ B₁ : ℝ, 0 ≤ B₁ ∧ ∀ p : V, ‖p‖ ≤ 1 → |d₁ p| ≤ B₁ :=
    directionalSlope_bounded_on_unitBall hf₁ hxInter.1 hdom₁ hsec₁
  have hbound₂ :
      ∃ B₂ : ℝ, 0 ≤ B₂ ∧ ∀ p : V, ‖p‖ ≤ 1 → |d₂ p| ≤ B₂ :=
    directionalSlope_bounded_on_unitBall hf₂ hxInter.2 hdom₂ hsec₂
  let d : V → ℝ := fun p ↦ α₁ * d₁ p + α₂ * d₂ p
  have hdom :
      ∀ p : V,
        ∀ᶠ α : ℝ in 𝓝[>] (0 : ℝ), x + α • p ∈ dom (((α₁ : WithTop ℝ) • f₁) + ((α₂ : WithTop ℝ) • f₂)) := by
    intro p
    filter_upwards [hdom₁ p, hdom₂ p] with α hα₁_dom hα₂_dom
    have hmem : x + α • p ∈ dom (((α₁ : WithTop ℝ) • f₁) + ((α₂ : WithTop ℝ) • f₂)) := by
      rw [withTopEffectiveDomain_nonneg_weighted_add_eq_inter_of_pos hα₁ hα₂]
      exact ⟨hα₁_dom, hα₂_dom⟩
    exact hmem
  have hxScaled₁ : x ∈ dom (((α₁ : WithTop ℝ) • f₁)) := by
    exact (mem_dom_smul_iff_of_pos f₁ hα₁).2 (interior_subset hxInter.1)
  have hxScaled₂ : x ∈ dom (((α₂ : WithTop ℝ) • f₂)) := by
    exact (mem_dom_smul_iff_of_pos f₂ hα₂).2 (interior_subset hxInter.2)
  have hscaled₁ : ClosedConvexFunction (((α₁ : WithTop ℝ) • f₁)) :=
    ClosedConvexFunction.pos_smul f₁ hf₁ hα₁
  have hscaled₂ : ClosedConvexFunction (((α₂ : WithTop ℝ) • f₂)) :=
    ClosedConvexFunction.pos_smul f₂ hf₂ hα₂
  have hxSumReal :
      withTopRealPart (((α₁ : WithTop ℝ) • f₁) + ((α₂ : WithTop ℝ) • f₂)) x =
        α₁ * withTopRealPart f₁ x + α₂ * withTopRealPart f₂ x := by
    calc
      withTopRealPart (((α₁ : WithTop ℝ) • f₁) + ((α₂ : WithTop ℝ) • f₂)) x
          =
            withTopRealPart (((α₁ : WithTop ℝ) • f₁) : V → WithTop ℝ) x +
              withTopRealPart (((α₂ : WithTop ℝ) • f₂) : V → WithTop ℝ) x := by
                simpa using
                  ClosedConvexOn.withTopRealPart_add_of_mem_inter
                    hscaled₁ hscaled₂ ⟨hxScaled₁, hxScaled₂⟩
      _ = α₁ * withTopRealPart f₁ x + α₂ * withTopRealPart f₂ x := by
            rw [ClosedConvexOn.withTopRealPart_smul_of_mem_feasible,
              ClosedConvexOn.withTopRealPart_smul_of_mem_feasible]
  have hsec :
      ∀ p : V,
        Filter.Tendsto
          (fun α : ℝ ↦
            (withTopRealPart
                (((α₁ : WithTop ℝ) • f₁) + ((α₂ : WithTop ℝ) • f₂))
                (x + α • p) -
              withTopRealPart
                (((α₁ : WithTop ℝ) • f₁) + ((α₂ : WithTop ℝ) • f₂)) x) / α)
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (d p)) := by
    intro p
    have hscaledSec₁ :
        Filter.Tendsto
          (fun α : ℝ ↦ α₁ *
            ((withTopRealPart f₁ (x + α • p) - withTopRealPart f₁ x) / α))
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (α₁ * d₁ p)) :=
      (hsec₁ p).const_mul α₁
    have hscaledSec₂ :
        Filter.Tendsto
          (fun α : ℝ ↦ α₂ *
            ((withTopRealPart f₂ (x + α • p) - withTopRealPart f₂ x) / α))
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (α₂ * d₂ p)) :=
      (hsec₂ p).const_mul α₂
    have heq :
        (fun α : ℝ ↦
          (withTopRealPart
              (((α₁ : WithTop ℝ) • f₁) + ((α₂ : WithTop ℝ) • f₂))
              (x + α • p) -
            withTopRealPart
              (((α₁ : WithTop ℝ) • f₁) + ((α₂ : WithTop ℝ) • f₂)) x) / α) =ᶠ[nhdsWithin
                (0 : ℝ) (Set.Ioi 0)]
          fun α : ℝ ↦
            α₁ * ((withTopRealPart f₁ (x + α • p) - withTopRealPart f₁ x) / α) +
              α₂ * ((withTopRealPart f₂ (x + α • p) - withTopRealPart f₂ x) / α) := by
      have hpos :
          ∀ᶠ α : ℝ in 𝓝[>] (0 : ℝ), 0 < α := by
        simpa using
          (eventually_mem_nhdsWithin :
            ∀ᶠ α : ℝ in 𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ), α ∈ Set.Ioi (0 : ℝ))
      filter_upwards [hdom₁ p, hdom₂ p, hpos] with α hα₁_dom hα₂_dom hα_pos
      have hyScaled₁ : x + α • p ∈ dom (((α₁ : WithTop ℝ) • f₁)) := by
        exact (mem_dom_smul_iff_of_pos f₁ hα₁).2 hα₁_dom
      have hyScaled₂ : x + α • p ∈ dom (((α₂ : WithTop ℝ) • f₂)) := by
        exact (mem_dom_smul_iff_of_pos f₂ hα₂).2 hα₂_dom
      have hySumReal :
          withTopRealPart
              (((α₁ : WithTop ℝ) • f₁) + ((α₂ : WithTop ℝ) • f₂))
              (x + α • p) =
            α₁ * withTopRealPart f₁ (x + α • p) +
              α₂ * withTopRealPart f₂ (x + α • p) := by
        calc
          withTopRealPart
              (((α₁ : WithTop ℝ) • f₁) + ((α₂ : WithTop ℝ) • f₂))
              (x + α • p)
              =
                withTopRealPart (((α₁ : WithTop ℝ) • f₁) : V → WithTop ℝ) (x + α • p) +
                  withTopRealPart (((α₂ : WithTop ℝ) • f₂) : V → WithTop ℝ) (x + α • p) := by
                    simpa using
                      ClosedConvexOn.withTopRealPart_add_of_mem_inter
                        hscaled₁ hscaled₂ ⟨hyScaled₁, hyScaled₂⟩
          _ =
              α₁ * withTopRealPart f₁ (x + α • p) +
                α₂ * withTopRealPart f₂ (x + α • p) := by
                  rw [ClosedConvexOn.withTopRealPart_smul_of_mem_feasible,
                    ClosedConvexOn.withTopRealPart_smul_of_mem_feasible]
      rw [hySumReal, hxSumReal]
      field_simp [hα_pos.ne']
      ring
    have hsumScaled :=
      hscaledSec₁.add hscaledSec₂
    simpa [d] using hsumScaled.congr' heq.symm
  intro g hg
  have hgModel : g ∈ ∂ (fun p : V ↦ ((d p : ℝ) : WithTop ℝ))(0) := by
    rw [subdifferential_directionalSlope_zero_eq
        (((α₁ : WithTop ℝ) • f₁) + ((α₂ : WithTop ℝ) • f₂))
        (ClosedConvexFunction.nonneg_weighted_add hf₁ hf₂ hα₁.le hα₂.le)
        hx hdom hsec]
    exact hg
  have hgSplit :
      g ∈
        α₁ • ∂ (fun p : V ↦ ((d₁ p : ℝ) : WithTop ℝ))(0) +
          α₂ • ∂ (fun p : V ↦ ((d₂ p : ℝ) : WithTop ℝ))(0) :=
    mem_weighted_originModel_sum_of_mem_subdifferential
      hα₁ hα₂ hzero₁ hzero₂ hhom₁ hhom₂ hadd₁ hadd₂ hbound₁ hbound₂ hgModel
  rw [subdifferential_directionalSlope_zero_eq
      f₁ hf₁ hxInter.1 hdom₁ hsec₁,
    subdifferential_directionalSlope_zero_eq
      f₂ hf₂ hxInter.2 hdom₂ hsec₂] at hgSplit
  exact hgSplit

end WithTopConvexAnalysis

variable [CompleteSpace V]

/-- When both weights are strictly positive, the
same subdifferential formula can be stated using the interior of the effective domain of the
canonical weighted pointwise sum. -/
theorem subdifferential_nonneg_weighted_add_eq_of_pos
    (hf₁ : ClosedConvexFunction f₁)
    (hf₂ : ClosedConvexFunction f₂)
    (hα₁ : 0 < α₁)
    (hα₂ : 0 < α₂)
    {x : V}
    (hx : x ∈ interior (dom ((α₁ : WithTop ℝ) • f₁ + (α₂ : WithTop ℝ) • f₂))) :
    ∂ (((α₁ : WithTop ℝ) • f₁ + (α₂ : WithTop ℝ) • f₂))(x) =
      α₁ • ∂ f₁(x) + α₂ • ∂ f₂(x) := by
  -- The positive-weight corollary is exactly the forward inclusion plus the remaining reverse
  -- inclusion proved on the canonical weighted pointwise sum.
  refine Set.Subset.antisymm ?_ ?_
  · exact weighted_subdifferential_reverse_subset_of_pos hf₁ hf₂ hα₁ hα₂ hx
  · exact weightedSubdifferential_subset hα₁ hα₂

namespace WithTopConvexAnalysis

/-- If `f₁` and `f₂` are closed convex and `α₁, α₂ ≥ 0`, then for the
book-style restricted-domain weighted sum `f = weightedAdd α₁ α₂ f₁ f₂` one has
`interior (dom f) = interior (dom f₁) ∩ interior (dom f₂)`, and at every
`x ∈ interior (dom f)` the subdifferential of `f` equals the Minkowski sum of the scaled
pointwise subdifferentials. -/
theorem subdifferential_weightedAdd_eq
    (hf₁ : ClosedConvexFunction f₁)
    (hf₂ : ClosedConvexFunction f₂)
    (hα₁ : 0 ≤ α₁)
    (hα₂ : 0 ≤ α₂)
    {x : V}
    (hx : x ∈ interior (dom (weightedAdd α₁ α₂ f₁ f₂))) :
    ∂ (weightedAdd α₁ α₂ f₁ f₂)(x) =
      α₁ • ∂ f₁(x) + α₂ • ∂ f₂(x) := by
  have hpositive :
      0 < α₁ → 0 < α₂ →
        ∂ (weightedAdd α₁ α₂ f₁ f₂)(x) =
          α₁ • ∂ f₁(x) + α₂ • ∂ f₂(x) := by
    intro hα₁_pos hα₂_pos
    have hx' : x ∈ interior (dom ((α₁ : WithTop ℝ) • f₁ + (α₂ : WithTop ℝ) • f₂)) := by
      -- Rewrite both interior-domain descriptions to the same intersection of summand interiors.
      rw [interior_effectiveDomain_nonneg_weighted_add_eq_of_pos hα₁_pos hα₂_pos]
      simpa [interior_dom_weightedAdd] using hx
    have hcanon :=
      subdifferential_nonneg_weighted_add_eq_of_pos hf₁ hf₂ hα₁_pos hα₂_pos hx'
    simpa [weightedAdd_eq_pointwise_of_pos f₁ f₂ hα₁_pos hα₂_pos] using hcanon
  rcases eq_or_lt_of_le hα₁ with rfl | hα₁_pos
  · rcases eq_or_lt_of_le hα₂ with rfl | hα₂_pos
    · have hxInter : x ∈ interior (dom f₁) ∩ interior (dom f₂) := by
        simpa [interior_dom_weightedAdd] using hx
      have hnonempty₁ : (∂ f₁(x)).Nonempty :=
        subdifferential_nonempty_of_mem_interior hf₁ hxInter.1
      have hnonempty₂ : (∂ f₂(x)).Nonempty :=
        subdifferential_nonempty_of_mem_interior hf₂ hxInter.2
      -- When both coefficients vanish, every scalar-multiple term collapses to `{0}`.
      rw [subdifferential_weightedAdd_zero_zero_eq_singleton_zero hx,
        Set.zero_smul_set hnonempty₁, Set.zero_smul_set hnonempty₂]
      ext g
      simp
    · have hxInter : x ∈ interior (dom f₁) ∩ interior (dom f₂) := by
        simpa [interior_dom_weightedAdd] using hx
      have hxScaled :
          x ∈ interior (dom (((α₂ : WithTop ℝ) • f₂))) := by
        have hdom :
            dom (((α₂ : WithTop ℝ) • f₂)) = dom f₂ := by
          ext y
          simpa using (mem_dom_smul_iff_of_pos f₂ hα₂_pos : y ∈ dom (((α₂ : WithTop ℝ) • f₂)) ↔ y ∈ dom f₂)
        simpa [hdom] using hxInter.2
      have hnonempty₁ : (∂ f₁(x)).Nonempty :=
        subdifferential_nonempty_of_mem_interior hf₁ hxInter.1
      -- Restrict the zero-left branch back to the unconstrained scaled subdifferential.
      rw [subdifferential_weightedAdd_zero_left_eq_constrained f₁ f₂ hα₂_pos]
      rw [constrainedSubdifferential_eq_of_mem_interior
          (((α₂ : WithTop ℝ) • f₂))
          (ClosedConvexFunction.pos_smul f₂ hf₂ hα₂_pos)
          hxInter.1 hxScaled]
      rw [subdifferential_pos_smul_eq f₂ hα₂_pos]
      rw [Set.zero_smul_set hnonempty₁]
      simp
  · rcases eq_or_lt_of_le hα₂ with rfl | hα₂_pos
    · have hxInter : x ∈ interior (dom f₁) ∩ interior (dom f₂) := by
        simpa [interior_dom_weightedAdd] using hx
      have hxScaled :
          x ∈ interior (dom (((α₁ : WithTop ℝ) • f₁))) := by
        have hdom :
            dom (((α₁ : WithTop ℝ) • f₁)) = dom f₁ := by
          ext y
          simpa using (mem_dom_smul_iff_of_pos f₁ hα₁_pos : y ∈ dom (((α₁ : WithTop ℝ) • f₁)) ↔ y ∈ dom f₁)
        simpa [hdom] using hxInter.1
      have hnonempty₂ : (∂ f₂(x)).Nonempty :=
        subdifferential_nonempty_of_mem_interior hf₂ hxInter.2
      -- Symmetrically, the zero-right branch reduces to the scaled first summand.
      rw [subdifferential_weightedAdd_zero_right_eq_constrained f₁ f₂ hα₁_pos]
      rw [constrainedSubdifferential_eq_of_mem_interior
          (((α₁ : WithTop ℝ) • f₁))
          (ClosedConvexFunction.pos_smul f₁ hf₁ hα₁_pos)
          hxInter.2 hxScaled]
      rw [subdifferential_pos_smul_eq f₁ hα₁_pos]
      rw [Set.zero_smul_set hnonempty₂]
      simp
    · exact hpositive hα₁_pos hα₂_pos

end WithTopConvexAnalysis

end

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ReasLib.Analysis.Normed.Operator.LowerBound

/-!
# Local estimates for invertible Fréchet derivatives

For a C¹ self-map of a complete normed space with invertible derivative at a point,
the derivatives remain invertible nearby and their inverses are continuous at
the point and locally bounded in operator norm. The module also gives a common
ball for estimates on the derivative, its inverse, and the first-order remainder.

An invertible derivative bounds the norm of the function increment above and below
by multiples of the displacement from the base point. At a regular zero, where a
real self-map vanishes, is C¹ nearby, and has invertible derivative, these become
two-sided bounds on the residual norm.
-/

public section

open scoped Topology

namespace ContDiffAt

variable {𝕜 E : Type*}
variable [NontriviallyNormedField 𝕜]
variable [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- The range of continuous linear equivalences is a neighborhood of any invertible
continuous linear endomorphism of a complete normed space. -/
private lemma range_equiv_mem_nhds_of_isInvertible {A : E →L[𝕜] E} (hA : A.IsInvertible) :
    Set.range (fun e : E ≃L[𝕜] E ↦ (e : E →L[𝕜] E)) ∈ nhds A := by
  -- Re-express the invertible map as a continuous linear equivalence and use its standard
  -- neighborhood in the ambient operator space.
  rcases hA with ⟨e, rfl⟩
  simpa using e.nhds

/-- If a self-map `F` is `C¹` at `xStar` and its Fréchet derivative there is invertible,
then the derivative is invertible throughout some open ball about `xStar`. -/
theorem exists_isInvertible_fderiv_ball
    {F : E → E} {xStar : E}
    (h_contDiff : ContDiffAt 𝕜 1 F xStar)
    (h_invertible : (fderiv 𝕜 F xStar).IsInvertible) :
    ∃ δ > 0, ∀ ⦃y : E⦄, ‖y - xStar‖ < δ → (fderiv 𝕜 F y).IsInvertible := by
  -- Continuity of `fderiv` pulls the neighborhood of invertible operators back to a
  -- neighborhood of the base point.
  have h_fderiv : ContinuousAt (fderiv 𝕜 F) xStar :=
    h_contDiff.continuousAt_fderiv one_ne_zero
  have h_range :
      Set.range (fun e : E ≃L[𝕜] E ↦ (e : E →L[𝕜] E)) ∈ nhds (fderiv 𝕜 F xStar) :=
    range_equiv_mem_nhds_of_isInvertible h_invertible
  have h_near :
      {y : E | fderiv 𝕜 F y ∈ Set.range (fun e : E ≃L[𝕜] E ↦ (e : E →L[𝕜] E))} ∈ nhds xStar :=
    h_fderiv h_range
  rcases Metric.mem_nhds_iff.mp h_near with ⟨δ, hδ, hδsub⟩
  refine ⟨δ, hδ, ?_⟩
  intro y hy
  have hy_ball : y ∈ Metric.ball xStar δ := by
    simpa [Metric.mem_ball, dist_eq_norm] using hy
  rcases hδsub hy_ball with ⟨e, he⟩
  -- Membership in the range produces a nearby continuous linear equivalence witnessing
  -- invertibility of the derivative at `y`.
  simpa [he] using (ContinuousLinearMap.isInvertible_equiv (f := e))

/-- If a self-map `F` is `C¹` at `xStar` and its Fréchet derivative there is invertible,
then the map `y ↦ (fderiv 𝕜 F y).inverse` is continuous at `xStar`. -/
theorem continuousAt_inverse_fderiv
    {F : E → E} {xStar : E}
    (h_contDiff : ContDiffAt 𝕜 1 F xStar)
    (h_invertible : (fderiv 𝕜 F xStar).IsInvertible) :
    ContinuousAt (fun y : E ↦ (fderiv 𝕜 F y).inverse) xStar := by
  -- Compose the continuity of `fderiv` with the inverse-map continuity at the invertible base
  -- derivative.
  have h_fderiv : ContinuousAt (fderiv 𝕜 F) xStar :=
    h_contDiff.continuousAt_fderiv one_ne_zero
  have h_inverse :
      ContinuousAt (fun A : E →L[𝕜] E ↦ A.inverse) (fderiv 𝕜 F xStar) := by
    exact (h_invertible.contDiffAt_map_inverse (𝕜 := 𝕜) (n := 1)).continuousAt
  exact h_inverse.comp' h_fderiv

/-- If a self-map `F` is `C¹` at `xStar` and its Fréchet derivative there is invertible,
then the inverse derivative norms on some open ball about `xStar` are bounded by the
inverse derivative norm at `xStar` plus one. -/
private lemma exists_norm_inverse_fderiv_le_add_one
    (F : E → E) (xStar : E)
    (h_contDiff : ContDiffAt 𝕜 1 F xStar)
    (h_invertible : (fderiv 𝕜 F xStar).IsInvertible) :
    ∃ δ > 0, ∀ ⦃y : E⦄, ‖y - xStar‖ < δ →
      ‖(fderiv 𝕜 F y).inverse‖ ≤ ‖(fderiv 𝕜 F xStar).inverse‖ + 1 := by
  have h_inverseFderiv : ContinuousAt (fun y : E ↦ (fderiv 𝕜 F y).inverse) xStar :=
    h_contDiff.continuousAt_inverse_fderiv h_invertible
  have h_near :
      {y : E | ‖(fderiv 𝕜 F y).inverse - (fderiv 𝕜 F xStar).inverse‖ < 1} ∈ nhds xStar := by
    simpa [Set.preimage, Metric.mem_ball, dist_eq_norm] using
      h_inverseFderiv (Metric.ball_mem_nhds ((fderiv 𝕜 F xStar).inverse) zero_lt_one)
  rcases Metric.mem_nhds_iff.mp h_near with ⟨δ, hδ, hδsub⟩
  refine ⟨δ, hδ, ?_⟩
  intro y hy
  have hy_ball : y ∈ Metric.ball xStar δ := by
    simpa [Metric.mem_ball, dist_eq_norm] using hy
  have hclose :
      ‖(fderiv 𝕜 F y).inverse - (fderiv 𝕜 F xStar).inverse‖ < 1 := hδsub hy_ball
  have htriangle :
      ‖(fderiv 𝕜 F y).inverse‖ ≤
        ‖(fderiv 𝕜 F y).inverse - (fderiv 𝕜 F xStar).inverse‖ +
          ‖(fderiv 𝕜 F xStar).inverse‖ := by
    -- Rewrite the target inverse as a sum with the base inverse, then apply the triangle
    -- inequality in the operator norm.
    calc
      ‖(fderiv 𝕜 F y).inverse‖ =
          ‖((fderiv 𝕜 F y).inverse - (fderiv 𝕜 F xStar).inverse) +
              (fderiv 𝕜 F xStar).inverse‖ := by
            rw [sub_add_cancel]
      _ ≤ ‖(fderiv 𝕜 F y).inverse - (fderiv 𝕜 F xStar).inverse‖ +
            ‖(fderiv 𝕜 F xStar).inverse‖ :=
          norm_add_le _ _
  have hclose_le :
      ‖(fderiv 𝕜 F y).inverse - (fderiv 𝕜 F xStar).inverse‖ ≤ 1 :=
    le_of_lt hclose
  have hsum :
      ‖(fderiv 𝕜 F y).inverse - (fderiv 𝕜 F xStar).inverse‖ +
          ‖(fderiv 𝕜 F xStar).inverse‖ ≤
        1 + ‖(fderiv 𝕜 F xStar).inverse‖ := by
    -- Add the base inverse norm to both sides of the distance estimate.
    simpa [add_comm, add_left_comm, add_assoc] using
      add_le_add_left hclose_le ‖(fderiv 𝕜 F xStar).inverse‖
  have hbound' :
      ‖(fderiv 𝕜 F y).inverse‖ ≤ 1 + ‖(fderiv 𝕜 F xStar).inverse‖ :=
    le_trans htriangle hsum
  simpa [add_comm] using hbound'

/-- If a self-map `F` is `C¹` at `xStar` and its Fréchet derivative there is invertible,
then on some open ball about `xStar` all derivatives are invertible and their inverse
operator norms have a common positive bound. -/
theorem exists_isInvertible_fderiv_and_norm_inverse_le
    {F : E → E} {xStar : E}
    (h_contDiff : ContDiffAt 𝕜 1 F xStar)
    (h_invertible : (fderiv 𝕜 F xStar).IsInvertible) :
    ∃ δ > 0, ∃ ξ > 0, ∀ ⦃y : E⦄, ‖y - xStar‖ < δ →
      (fderiv 𝕜 F y).IsInvertible ∧ ‖(fderiv 𝕜 F y).inverse‖ ≤ ξ := by
  -- Combine the local invertibility and local inverse-norm estimates on a common smaller ball.
  rcases h_contDiff.exists_isInvertible_fderiv_ball h_invertible with ⟨δ₁, hδ₁, hinv⟩
  rcases exists_norm_inverse_fderiv_le_add_one F xStar h_contDiff h_invertible with
    ⟨δ₂, hδ₂, hbound⟩
  let ξ : ℝ := ‖(fderiv 𝕜 F xStar).inverse‖ + 1
  have hξ : 0 < ξ := by
    exact add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ξ, hξ, ?_⟩
  intro y hy
  have hy₁ : ‖y - xStar‖ < δ₁ := lt_of_lt_of_le hy (min_le_left _ _)
  have hy₂ : ‖y - xStar‖ < δ₂ := lt_of_lt_of_le hy (min_le_right _ _)
  -- The smaller radius inherits both conclusions from the two helper lemmas.
  exact ⟨hinv hy₁, by simpa [ξ] using hbound hy₂⟩

end ContDiffAt

section PointwiseBounds

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
variable [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- For any positive coefficient, the first-order remainder is bounded by that
coefficient times the displacement norm on a sufficiently small open ball. -/
private theorem exists_norm_fderiv_remainder_le
    {f : E → F} {A : E →L[𝕜] F} {x : E}
    (h : HasFDerivAt f A x) {γ : ℝ} (hγ : 0 < γ) :
    ∃ δ > 0, ∀ {y : E}, ‖y - x‖ < δ →
      ‖f y - f x - A (y - x)‖ ≤ γ * ‖y - x‖ := by
  have hremainder : ∀ᶠ y in nhds x,
      ‖f y - f x - A (y - x)‖ ≤ γ * ‖y - x‖ := by
    simpa using h.isLittleO.bound hγ
  rcases Metric.eventually_nhds_iff_ball.mp hremainder with ⟨δ, hδ, hbound⟩
  refine ⟨δ, hδ, ?_⟩
  intro y hy
  exact hbound y (by simpa [Metric.mem_ball, dist_eq_norm] using hy)

/-- If the Fréchet derivative `A` at `x` is invertible, the norm of the increment
`f y - f x` is bounded below by `(1 / α) * ‖y - x‖` and above by `α * ‖y - x‖`
on an open ball about `x`, with `β = ‖A.inverse‖` and
`α = max (‖A‖ + 1 / (2 * β)) (2 * β)`. -/
theorem HasFDerivAt.exists_norm_sub_bounds_of_isInvertible
    {f : E → F} {A : E →L[𝕜] F} {x : E}
    (h : HasFDerivAt f A x) (hA : A.IsInvertible) :
    let β : ℝ := ‖A.inverse‖
    let α : ℝ := max (‖A‖ + 1 / (2 * β)) (2 * β)
    ∃ δ > 0, ∀ ⦃y : E⦄, ‖y - x‖ < δ →
      (1 / α) * ‖y - x‖ ≤ ‖f y - f x‖ ∧ ‖f y - f x‖ ≤ α * ‖y - x‖ := by
  let β : ℝ := ‖A.inverse‖
  let γ : ℝ := 1 / (2 * β)
  let α : ℝ := max (‖A‖ + γ) (2 * β)
  change ∃ δ > 0, ∀ ⦃y : E⦄, ‖y - x‖ < δ →
    (1 / α) * ‖y - x‖ ≤ ‖f y - f x‖ ∧ ‖f y - f x‖ ≤ α * ‖y - x‖
  have hinverse (z : E) : ‖z‖ ≤ β * ‖A z‖ :=
    A.norm_le_norm_inverse_mul_norm_apply hA z
  by_cases hβ : β = 0
  · refine ⟨1, zero_lt_one, ?_⟩
    intro y _
    -- A zero inverse norm forces every displacement to vanish.
    have hzero : ‖y - x‖ ≤ 0 := by simpa [hβ] using hinverse (y - x)
    have hy : y = x :=
      sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hzero (norm_nonneg _)))
    simp [hy]
  · have hβ_nonneg : 0 ≤ β := norm_nonneg _
    have hβ_pos : 0 < β := lt_of_le_of_ne hβ_nonneg (Ne.symm hβ)
    have htwoβ_pos : 0 < 2 * β := mul_pos (by norm_num) hβ_pos
    have hγ_pos : 0 < γ := one_div_pos.mpr htwoβ_pos
    rcases exists_norm_fderiv_remainder_le h hγ_pos with ⟨δ, hδ, hremainder⟩
    refine ⟨δ, hδ, ?_⟩
    intro y hy
    let e := y - x
    let r := f y - f x
    have hrem : ‖r - A e‖ ≤ γ * ‖e‖ := hremainder hy
    have hupper : ‖r‖ ≤ α * ‖e‖ := by
      calc
        ‖r‖ = ‖(r - A e) + A e‖ := by rw [sub_add_cancel]
        _ ≤ ‖r - A e‖ + ‖A e‖ := norm_add_le _ _
        _ ≤ γ * ‖e‖ + ‖A‖ * ‖e‖ := add_le_add hrem (A.le_opNorm e)
        _ = (‖A‖ + γ) * ‖e‖ := by ring
        _ ≤ α * ‖e‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    have himage : ‖A e‖ ≤ ‖r‖ + γ * ‖e‖ := by
      calc
        ‖A e‖ = ‖r - (r - A e)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖r‖ + ‖r - A e‖ := norm_sub_le _ _
        _ ≤ ‖r‖ + γ * ‖e‖ := add_le_add_right hrem _
    have hβγ : β * γ = (1 : ℝ) / 2 := by
      dsimp [γ]
      field_simp [hβ]
    have htwoβ : ‖e‖ ≤ (2 * β) * ‖r‖ := by
      -- The choice of γ makes the scaled remainder at most half the displacement.
      have hstep : ‖e‖ ≤ β * ‖r‖ + (1 / 2 : ℝ) * ‖e‖ := by
        calc
          ‖e‖ ≤ β * ‖A e‖ := hinverse e
          _ ≤ β * (‖r‖ + γ * ‖e‖) := mul_le_mul_of_nonneg_left himage hβ_nonneg
          _ = β * ‖r‖ + (β * γ) * ‖e‖ := by ring
          _ = β * ‖r‖ + (1 / 2 : ℝ) * ‖e‖ := by rw [hβγ]
      linarith only [hstep]
    have hα_ge : 2 * β ≤ α := le_max_right _ _
    have hα_pos : 0 < α := htwoβ_pos.trans_le hα_ge
    have hα_mul : ‖e‖ ≤ α * ‖r‖ :=
      htwoβ.trans (mul_le_mul_of_nonneg_right hα_ge (norm_nonneg r))
    have hlower : ‖e‖ / α ≤ ‖r‖ :=
      (div_le_iff₀ hα_pos).2 (by rwa [mul_comm ‖r‖ α])
    exact ⟨by simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using hlower, hupper⟩

end PointwiseBounds

section RegularZero

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A point `xStar` is a regular zero of `F : E → E` when `F xStar = 0`, `F` is continuously
differentiable on a neighborhood of `xStar`, and `fderiv ℝ F xStar` is invertible. -/
@[expose] def IsRegularZero (F : E → E) (xStar : E) : Prop :=
  F xStar = 0 ∧
    (∃ s ∈ nhds xStar, ContDiffOn ℝ 1 F s) ∧
    (fderiv ℝ F xStar).IsInvertible

/-- The regular-zero condition is equivalent to vanishing, neighborhood C¹ regularity,
and invertibility of the derivative at the zero. -/
theorem isRegularZero_iff (F : E → E) (xStar : E) :
    IsRegularZero F xStar ↔
      F xStar = 0 ∧
        (∃ s ∈ nhds xStar, ContDiffOn ℝ 1 F s) ∧
        (fderiv ℝ F xStar).IsInvertible :=
  Iff.rfl

/-- A self-map `F` of a real normed space has a regular zero if and only if there is a point
where `F` vanishes, is continuously differentiable on a neighborhood, and has an invertible
Fréchet derivative at that point. -/
theorem exists_isRegularZero_iff (F : E → E) :
    (∃ xStar : E, IsRegularZero F xStar) ↔
      ∃ xStar : E,
        F xStar = 0 ∧
          (∃ s ∈ nhds xStar, ContDiffOn ℝ 1 F s) ∧
          (fderiv ℝ F xStar).IsInvertible := by
  constructor
  · rintro ⟨xStar, hxStar⟩
    exact ⟨xStar, (isRegularZero_iff F xStar).mp hxStar⟩
  · rintro ⟨xStar, hxStar⟩
    exact ⟨xStar, (isRegularZero_iff F xStar).mpr hxStar⟩

/-- A regular zero of F has a C¹ germ at the zero. -/
theorem IsRegularZero.contDiffAt
    {F : E → E} {xStar : E}
    (h_regular : IsRegularZero F xStar) :
    ContDiffAt ℝ 1 F xStar := by
  -- The neighborhood `C¹` witness in `IsRegularZero` immediately yields the pointwise `C¹` fact.
  rcases h_regular with ⟨_, ⟨s, hs_nhds, hs_contDiff⟩, _⟩
  exact hs_contDiff.contDiffAt hs_nhds

/-- Near a regular zero, the first-order remainder is bounded by any prescribed
positive multiple of the displacement norm on a sufficiently small open ball. -/
theorem IsRegularZero.exists_norm_remainder_le
    {F : E → E} {xStar : E} {γ : ℝ} (h : IsRegularZero F xStar) (hγ : 0 < γ) :
    ∃ δ > 0, ∀ {y : E}, ‖y - xStar‖ < δ →
      ‖F y - F xStar - fderiv ℝ F xStar (y - xStar)‖ ≤ γ * ‖y - xStar‖ :=
  exists_norm_fderiv_remainder_le h.contDiffAt.differentiableAt_one.hasFDerivAt hγ

/-- Near a regular zero `xStar`, the residual norm `‖F y‖` lies between
`(1 / α) * ‖y - xStar‖` and `α * ‖y - xStar‖`, where
`β = ‖(fderiv ℝ F xStar).inverse‖` and
`α = max (‖fderiv ℝ F xStar‖ + 1 / (2 * β)) (2 * β)`. -/
theorem IsRegularZero.exists_norm_bounds
    {F : E → E} {xStar : E} (h : IsRegularZero F xStar) :
    let β : ℝ := ‖(fderiv ℝ F xStar).inverse‖
    let α : ℝ := max (‖fderiv ℝ F xStar‖ + 1 / (2 * β)) (2 * β)
    ∃ δ > 0, ∀ ⦃y : E⦄, ‖y - xStar‖ < δ →
      (1 / α) * ‖y - xStar‖ ≤ ‖F y‖ ∧ ‖F y‖ ≤ α * ‖y - xStar‖ := by
  obtain ⟨hroot, _, hA⟩ := (isRegularZero_iff F xStar).mp h
  simpa only [hroot, sub_zero] using
    h.contDiffAt.differentiableAt_one.hasFDerivAt.exists_norm_sub_bounds_of_isInvertible hA

/-- If F is C¹ at xStar with invertible derivative, then for every positive γ there is a
common ball on which the derivatives are invertible, the derivatives and their inverses
differ from their values at xStar by at most γ, and the first-order remainder is bounded
by γ times the distance to xStar. -/
theorem ContDiffAt.exists_fderiv_inverse_remainder_bounds
    [CompleteSpace E] {F : E → E} {xStar : E}
    (hcontDiffAt : ContDiffAt ℝ 1 F xStar)
    (hAinv : (fderiv ℝ F xStar).IsInvertible)
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ δ > 0, ∀ {y : E}, ‖y - xStar‖ < δ →
      (fderiv ℝ F y).IsInvertible ∧
      ‖fderiv ℝ F y - fderiv ℝ F xStar‖ ≤ γ ∧
      ‖(fderiv ℝ F y).inverse - (fderiv ℝ F xStar).inverse‖ ≤ γ ∧
      ‖F y - F xStar - fderiv ℝ F xStar (y - xStar)‖ ≤ γ * ‖y - xStar‖ := by
  let A := fderiv ℝ F xStar
  rcases hcontDiffAt.exists_isInvertible_fderiv_ball hAinv with
    ⟨δinv, hδinv, hinv⟩
  have hderivCont : ContinuousAt (fderiv ℝ F) xStar :=
    hcontDiffAt.continuousAt_fderiv one_ne_zero
  have hderivSet :
      {y : E | ‖fderiv ℝ F y - A‖ < γ} ∈ nhds xStar := by
    simpa [Set.preimage, A, Metric.mem_ball, dist_eq_norm] using
      (hderivCont (Metric.ball_mem_nhds A hγ) :
        fderiv ℝ F ⁻¹' Metric.ball A γ ∈ nhds xStar)
  have hderivEvent :
      ∀ᶠ y in nhds xStar, ‖fderiv ℝ F y - A‖ < γ := by
    exact hderivSet
  rcases Metric.eventually_nhds_iff_ball.mp hderivEvent with ⟨δderiv, hδderiv, hderiv⟩
  have hinverseCont :
      ContinuousAt (fun y : E ↦ (fderiv ℝ F y).inverse) xStar :=
    hcontDiffAt.continuousAt_inverse_fderiv hAinv
  have hinverseSet :
      {y : E | ‖(fderiv ℝ F y).inverse - A.inverse‖ < γ} ∈ nhds xStar := by
    simpa [Set.preimage, A, Metric.mem_ball, dist_eq_norm] using
      (hinverseCont (Metric.ball_mem_nhds A.inverse hγ) :
        (fun y : E ↦ (fderiv ℝ F y).inverse) ⁻¹' Metric.ball A.inverse γ ∈ nhds xStar)
  have hinverseEvent :
      ∀ᶠ y in nhds xStar, ‖(fderiv ℝ F y).inverse - A.inverse‖ < γ := by
    exact hinverseSet
  rcases Metric.eventually_nhds_iff_ball.mp hinverseEvent with ⟨δinverse, hδinverse, hinverse⟩
  have hremainderEvent :
      ∀ᶠ y in nhds xStar,
        ‖F y - F xStar - A (y - xStar)‖ ≤ γ * ‖y - xStar‖ := by
    simpa [A] using
      hcontDiffAt.differentiableAt_one.hasFDerivAt.isLittleO.bound hγ
  rcases Metric.eventually_nhds_iff_ball.mp hremainderEvent with
    ⟨δremainder, hδremainder, hremainder⟩
  refine
    ⟨min δinv (min δderiv (min δinverse δremainder)),
      lt_min hδinv (lt_min hδderiv (lt_min hδinverse hδremainder)), ?_⟩
  intro y hy
  have hyinv : ‖y - xStar‖ < δinv := lt_of_lt_of_le hy (min_le_left _ _)
  have hyrest : ‖y - xStar‖ < min δderiv (min δinverse δremainder) :=
    lt_of_lt_of_le hy (min_le_right _ _)
  have hyderiv : ‖y - xStar‖ < δderiv := lt_of_lt_of_le hyrest (min_le_left _ _)
  have hyrest' : ‖y - xStar‖ < min δinverse δremainder :=
    lt_of_lt_of_le hyrest (min_le_right _ _)
  have hyinverse : ‖y - xStar‖ < δinverse := lt_of_lt_of_le hyrest' (min_le_left _ _)
  have hyremainder : ‖y - xStar‖ < δremainder := lt_of_lt_of_le hyrest' (min_le_right _ _)
  have hy_ball_deriv : y ∈ Metric.ball xStar δderiv := by
    simpa [Metric.mem_ball, dist_eq_norm, sub_eq_add_neg, norm_sub_rev] using hyderiv
  have hy_ball_inverse : y ∈ Metric.ball xStar δinverse := by
    simpa [Metric.mem_ball, dist_eq_norm, sub_eq_add_neg, norm_sub_rev] using hyinverse
  have hy_ball_remainder : y ∈ Metric.ball xStar δremainder := by
    simpa [Metric.mem_ball, dist_eq_norm, sub_eq_add_neg, norm_sub_rev] using hyremainder
  exact ⟨hinv hyinv, le_of_lt (hderiv y hy_ball_deriv), le_of_lt (hinverse y hy_ball_inverse),
    hremainder y hy_ball_remainder⟩

end RegularZero

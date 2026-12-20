/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import ReasLib.Analysis.Convex.Conjugate.Restricted
public import ReasLib.Analysis.SpecialFunctions.Huber
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import ReasLib.Analysis.InnerProductSpace.ClosedBall

/-!
# Fenchel conjugacy for the radial Huber penalty

For a positive parameter `ε`, the radial Huber penalty is the attained
supremum of the inner product minus `(ε / 2) * ‖y‖²` over the closed unit
ball. The whole-space conjugate of the penalty is that quadratic on the
closed unit ball and positive infinity outside it, so the ball is precisely
the effective domain of the conjugate.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces* (2017), Chapter 13.
-/

public section

namespace ConvexAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For `0 < ε`, each value of `inner ℝ x y - (ε / 2) * ‖y‖ ^ 2` on the
closed unit ball is bounded above by the radial Huber penalty `huberRadial ε x`. -/
private lemma integrandLeHuberPenaltyOfMemClosedUnitBall
    (ε : ℝ) (hε : 0 < ε) (x y : E)
    (hy : y ∈ Metric.closedBall (0 : E) 1) :
    inner ℝ x y - (ε / 2) * ‖y‖ ^ 2 ≤ huberRadial ε x := by
  have hy_norm : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.1 hy
  have hinner : inner ℝ x y ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
  by_cases hx : ‖x‖ ≤ ε
  · -- On the quadratic branch, complete the square after bounding the inner product.
    rw [huberRadial_of_norm_le ε x hx]
    have hquad :
        ‖x‖ * ‖y‖ - (ε / 2) * ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 / (2 * ε) := by
      apply (le_div_iff₀ (show 0 < 2 * ε by positivity)).2
      nlinarith only [sq_nonneg (‖x‖ - ε * ‖y‖)]
    exact (sub_le_sub_right hinner _).trans hquad
  · -- On the affine branch, the closed-unit-ball constraint gives the needed bound.
    have hx' : ε < ‖x‖ := lt_of_not_ge hx
    rw [huberRadial_of_lt_norm ε x hx']
    have haffine :
        ‖x‖ * ‖y‖ - (ε / 2) * ‖y‖ ^ 2 ≤ ‖x‖ - ε / 2 := by
      have hproduct : 0 ≤ (‖x‖ - ε) * (1 - ‖y‖) :=
        mul_nonneg (sub_nonneg.mpr hx'.le) (sub_nonneg.mpr hy_norm)
      have hsquare : 0 ≤ ε * (1 - ‖y‖) ^ 2 :=
        mul_nonneg hε.le (sq_nonneg _)
      nlinarith only [hproduct, hsquare]
    exact (sub_le_sub_right hinner _).trans haffine

/-- If `0 < ε` and `‖x‖ ≤ ε`, the point
`(1 / ε) • x` lies in the closed unit ball and attains `huberRadial ε x`. -/
private lemma quadraticBranchWitnessAttainsHuberPenalty
    (ε : ℝ) (hε : 0 < ε) (x : E) (hx : ‖x‖ ≤ ε) :
    (1 / ε) • x ∈ Metric.closedBall (0 : E) 1 ∧
      inner ℝ x ((1 / ε) • x) - (ε / 2) * ‖(1 / ε) • x‖ ^ 2 = huberRadial ε x := by
  have hy_norm : ‖(1 / ε) • x‖ ≤ 1 := by
    -- The quadratic witness scales `x` down by at most the unit-ball radius.
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hε)]
    have hscaled :
        (1 / ε) * ‖x‖ ≤ (1 / ε) * ε := by
      exact mul_le_mul_of_nonneg_left hx (by positivity)
    simpa only [one_div, inv_mul_cancel₀ hε.ne'] using hscaled
  constructor
  · -- The norm estimate is exactly the closed-unit-ball membership test.
    exact mem_closedBall_zero_iff.2 hy_norm
  · -- Evaluate the integrand at the quadratic-branch optimizer.
    rw [huberRadial_of_norm_le ε x hx]
    calc
      inner ℝ x ((1 / ε) • x) - (ε / 2) * ‖(1 / ε) • x‖ ^ 2
          = (1 / ε) * ‖x‖ ^ 2 - (ε / 2) * ‖(1 / ε) • x‖ ^ 2 := by
              rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      _ = (1 / ε) * ‖x‖ ^ 2 - (ε / 2) * (((1 / ε) * ‖x‖) ^ 2) := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hε)]
      _ = ‖x‖ ^ 2 / (2 * ε) := by
            have hεne : ε ≠ 0 := ne_of_gt hε
            field_simp [hεne]
            ring

/-- If `0 < ε < ‖x‖`, the unit-direction point
`‖x‖⁻¹ • x` lies in the closed unit ball and attains `huberRadial ε x`. -/
private lemma affineBranchWitnessAttainsHuberPenalty
    (ε : ℝ) (hε : 0 < ε) (x : E) (hx : ε < ‖x‖) :
    ‖x‖⁻¹ • x ∈ Metric.closedBall (0 : E) 1 ∧
      inner ℝ x (‖x‖⁻¹ • x) - (ε / 2) * ‖‖x‖⁻¹ • x‖ ^ 2 = huberRadial ε x := by
  have hx_norm_pos : 0 < ‖x‖ := lt_trans hε hx
  have hx_norm_ne : ‖x‖ ≠ 0 := ne_of_gt hx_norm_pos
  have hy_norm_eq : ‖‖x‖⁻¹ • x‖ = 1 := by
    -- The affine witness is the unit vector in the direction of `x`.
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (le_of_lt hx_norm_pos))]
    rw [inv_mul_cancel₀ hx_norm_ne]
  constructor
  · -- The unit-direction witness lands exactly on the boundary of the closed ball.
    exact mem_closedBall_zero_iff.2 hy_norm_eq.le
  · -- Evaluate the integrand at the affine-branch optimizer.
    rw [huberRadial_of_lt_norm ε x hx]
    calc
      inner ℝ x (‖x‖⁻¹ • x) - (ε / 2) * ‖‖x‖⁻¹ • x‖ ^ 2
          = ‖x‖⁻¹ * ‖x‖ ^ 2 - (ε / 2) * ‖‖x‖⁻¹ • x‖ ^ 2 := by
              rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      _ = ‖x‖⁻¹ * ‖x‖ ^ 2 - (ε / 2) * 1 ^ 2 := by
            rw [hy_norm_eq]
      _ = ‖x‖⁻¹ * ‖x‖ ^ 2 - ε / 2 := by simp
      _ = ‖x‖ - ε / 2 := by
            rw [pow_two, ← mul_assoc, inv_mul_cancel₀ hx_norm_ne, one_mul]

/-- For `0 < ε`, the radial Huber penalty at `x` is the greatest value of
`inner ℝ x y - (ε / 2) * ‖y‖ ^ 2` as `y` ranges over the closed unit ball
of a real inner product space. -/
theorem isGreatest_huberRadial_closedUnitBall (ε : ℝ) (hε : 0 < ε) (x : E) :
    IsGreatest
      ((fun y : E ↦ inner ℝ x y - (ε / 2) * ‖y‖ ^ 2) '' Metric.closedBall (0 : E) 1)
      (huberRadial ε x) := by
  constructor
  · by_cases hx : ‖x‖ ≤ ε
    · obtain ⟨hy, hvalue⟩ := quadraticBranchWitnessAttainsHuberPenalty ε hε x hx
      exact ⟨(1 / ε) • x, hy, hvalue⟩
    · obtain ⟨hy, hvalue⟩ := affineBranchWitnessAttainsHuberPenalty ε hε x (lt_of_not_ge hx)
      exact ⟨‖x‖⁻¹ • x, hy, hvalue⟩
  · rintro z ⟨y, hy, rfl⟩
    exact integrandLeHuberPenaltyOfMemClosedUnitBall ε hε x y hy

/-- For `0 < ε`, the radial Huber penalty at a Euclidean vector `x` equals
the real supremum of `inner ℝ x y - (ε / 2) * ‖y‖ ^ 2` over the closed unit ball. -/
theorem huberRadial_eq_sSup_closedUnitBall {d : ℕ} (ε : ℝ) (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin d)) :
    huberRadial ε x =
      sSup ((fun y : EuclideanSpace ℝ (Fin d) ↦ inner ℝ x y - (ε / 2) * ‖y‖ ^ 2) ''
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  (isGreatest_huberRadial_closedUnitBall ε hε x).csSup_eq.symm

/-- For `0 < ε`, the radial Huber penalty at a Euclidean vector `x`, viewed in
`EReal`, equals the restricted conjugate of `y ↦ (ε / 2) * ‖y‖ ^ 2` on the
closed unit ball, evaluated at `x`. -/
theorem huberRadial_eq_conjugateFunctional_closedUnitBall {d : ℕ} (ε : ℝ) (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin d)) :
    ((huberRadial ε x : ℝ) : EReal) =
      conjugateFunctional
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
        (fun y : EuclideanSpace ℝ (Fin d) ↦ (ε / 2) * ‖y‖ ^ 2)
        x := by
  obtain ⟨hmem, hbound⟩ := isGreatest_huberRadial_closedUnitBall ε hε x
  rw [conjugateFunctional_def]
  refine le_antisymm (le_sSup ?_) (sSup_le ?_)
  · obtain ⟨y, hy, hvalue⟩ := hmem
    refine ⟨y, hy, EReal.coe_eq_coe_iff.2 ?_⟩
    simpa only [real_inner_comm y x] using hvalue
  · rintro z ⟨y, hy, rfl⟩
    apply EReal.coe_le_coe_iff.2
    rw [real_inner_comm x y]
    exact hbound (Set.mem_image_of_mem _ hy)

/-- For `0 < ε` and `‖y‖ ≤ 1`, the conjugate integrand at every `x` is bounded
above by `(ε / 2) * ‖y‖ ^ 2`. -/
private lemma innerSubHuberRadial_le_quadratic
    (ε : ℝ) (hε : 0 < ε) (y : E) (hy : ‖y‖ ≤ 1) :
    ∀ x : E, inner ℝ x y - huberRadial ε x ≤ (ε / 2) * ‖y‖ ^ 2 := by
  intro x
  have hbound := integrandLeHuberPenaltyOfMemClosedUnitBall ε hε x y
    (mem_closedBall_zero_iff.2 hy)
  linarith only [hbound]

/-- For `0 < ε` and `‖y‖ ≤ 1`, the conjugate integrand at `ε • y` attains
the value `(ε / 2) * ‖y‖ ^ 2`. -/
private lemma innerSubHuberRadial_at_smul
    (ε : ℝ) (hε : 0 < ε) (y : E) (hy : ‖y‖ ≤ 1) :
    inner ℝ (ε • y) y - huberRadial ε (ε • y) = (ε / 2) * ‖y‖ ^ 2 := by
  have hwitnessNorm : ‖ε • y‖ ≤ ε := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hy hε.le
  -- The scaled vector lies in the quadratic branch of the penalty.
  calc
    inner ℝ (ε • y) y - huberRadial ε (ε • y)
        = ε * ‖y‖ ^ 2 - ‖ε • y‖ ^ 2 / (2 * ε) := by
            rw [real_inner_smul_left, real_inner_self_eq_norm_sq,
              huberRadial_of_norm_le ε (ε • y) hwitnessNorm]
    _ = ε * ‖y‖ ^ 2 - (ε * ‖y‖) ^ 2 / (2 * ε) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    _ = (ε / 2) * ‖y‖ ^ 2 := by
          field_simp [hε.ne']
          ring

/-- For `0 < ε` and `1 < ‖y‖`, the conjugate integrand along the ray
`t • NormedSpace.normalize y` exceeds any prescribed real threshold. -/
private lemma exists_lt_innerSubHuberRadial_of_one_lt_norm
    (ε : ℝ) (hε : 0 < ε) (y : E) (hy : 1 < ‖y‖) :
    ∀ M : ℝ, ∃ x : E, M < inner ℝ x y - huberRadial ε x := by
  intro M
  have hy' : 0 < ‖y‖ - 1 := sub_pos.mpr hy
  have hynz : y ≠ 0 := by
    intro hy0
    have h : (1 : ℝ) < 0 := by simpa only [hy0, norm_zero] using hy
    exact (not_lt_of_ge zero_le_one) h
  let t : ℝ := max ε ((M - ε / 2) / (‖y‖ - 1)) + 1
  have htε : ε < t := by
    dsimp [t]
    linarith only [le_max_left ε ((M - ε / 2) / (‖y‖ - 1))]
  have htbound : (M - ε / 2) / (‖y‖ - 1) < t := by
    dsimp [t]
    linarith only [le_max_right ε ((M - ε / 2) / (‖y‖ - 1))]
  have htpos : 0 < t := lt_trans hε htε
  have hnorm : ‖t • NormedSpace.normalize y‖ = t := by
    rw [norm_smul, Real.norm_eq_abs, NormedSpace.norm_normalize hynz, abs_of_pos htpos,
      mul_one]
  have hbranch : huberRadial ε (t • NormedSpace.normalize y) = t - ε / 2 := by
    rw [huberRadial_of_lt_norm ε (t • NormedSpace.normalize y) (hnorm.symm ▸ htε), hnorm]
  have hnormalize : inner ℝ (NormedSpace.normalize y) y = ‖y‖ :=
    (real_inner_comm y (NormedSpace.normalize y)).trans (real_inner_normalize_right y)
  -- On the affine branch the integrand grows with slope `‖y‖ - 1`.
  refine ⟨t • NormedSpace.normalize y, ?_⟩
  rw [real_inner_smul_left, hnormalize, hbranch]
  have hmul : M - ε / 2 < t * (‖y‖ - 1) := (div_lt_iff₀ hy').mp htbound
  linarith only [hmul]

/-- For `0 < ε` and `‖y‖ ≤ 1`, the whole-space conjugate of the radial
Huber penalty at `y` is the finite value `(ε / 2) * ‖y‖ ^ 2` in `EReal`. -/
theorem huberRadial_conjugate_eq_of_norm_le_one
    (ε : ℝ) (hε : 0 < ε) (y : E) (hy : ‖y‖ ≤ 1) :
    conjugateFunctional Set.univ (huberRadial ε) y =
      (((ε / 2) * ‖y‖ ^ 2 : ℝ) : EReal) := by
  rw [conjugateFunctional_univ_eq_sSup_range]
  refine le_antisymm (sSup_le ?_) (le_sSup ?_)
  · rintro z ⟨x, rfl⟩
    exact EReal.coe_le_coe (innerSubHuberRadial_le_quadratic ε hε y hy x)
  · exact ⟨ε • y, EReal.coe_eq_coe_iff.2 (innerSubHuberRadial_at_smul ε hε y hy)⟩

/-- For `0 < ε` and `1 < ‖y‖`, the whole-space conjugate of the radial
Huber penalty at `y` is positive infinity. -/
theorem huberRadial_conjugate_eq_top_of_one_lt_norm
    (ε : ℝ) (hε : 0 < ε) (y : E) (hy : 1 < ‖y‖) :
    conjugateFunctional Set.univ (huberRadial ε) y = ⊤ := by
  rw [conjugateFunctional_univ_eq_sSup_range, EReal.eq_top_iff_forall_lt]
  intro M
  obtain ⟨x, hx⟩ := exists_lt_innerSubHuberRadial_of_one_lt_norm ε hε y hy M
  exact lt_of_lt_of_le (EReal.coe_lt_coe hx) (le_sSup ⟨x, rfl⟩)

/-- For `0 < ε`, the conjugate set of the radial Huber penalty on the whole
space is the closed unit ball. -/
theorem mem_huberRadial_conjugateSet_iff_norm_le_one
    (ε : ℝ) (hε : 0 < ε) (y : E) :
    y ∈ conjugateSet Set.univ (huberRadial ε) ↔ ‖y‖ ≤ 1 := by
  rw [mem_conjugateSet_iff]
  constructor
  · intro hyfin
    by_contra hy
    rw [huberRadial_conjugate_eq_top_of_one_lt_norm ε hε y (lt_of_not_ge hy)] at hyfin
    exact (lt_irrefl ⊤) hyfin
  · intro hy
    rw [huberRadial_conjugate_eq_of_norm_le_one ε hε y hy]
    exact EReal.coe_lt_top ((ε / 2) * ‖y‖ ^ 2 : ℝ)

end ConvexAnalysis

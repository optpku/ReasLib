/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import ReasLib.Analysis.Normed.Nonexpansive
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import ReasLib.Analysis.InnerProductSpace.BestApproximationProjection
import ReasLib.Analysis.InnerProductSpace.ClosedBall

/-!
# Radial thresholding in real inner product spaces

Soft thresholding sends a vector inside the threshold ball to zero and decreases
the norm of a vector outside by the threshold. At a positive threshold in a real
Hilbert space it is the residual of projection onto the closed ball, so it is
firmly nonexpansive and its reflection is nonexpansive. The reflection can fail
firm nonexpansiveness in a nontrivial space.

Relaxed hard thresholding scales vectors outside the ball by a fixed factor and
vanishes inside it. A relaxation factor in `(0, 1)` gives quasinonexpansiveness.
At a positive threshold in a nontrivial space the jump across the sphere prevents
nonexpansiveness, and at factor one the map fails quasinonexpansiveness.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, Chapter 4.
-/

@[expose] public section

universe u

open scoped InnerProductSpace

section

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem firmlyNonexpansiveOn_univ_iff {T : H → H} :
    FirmlyNonexpansiveOn (Set.univ : Set H) T ↔
      ∀ x y : H, ‖T x - T y‖ ^ (2 : ℕ) ≤ ⟪T x - T y, x - y⟫_ℝ := by
  rw [firmlyNonexpansiveOn_iff]
  constructor
  · intro h x y
    have hxy :
        ‖T x - T y‖ ^ (2 : ℕ) + ‖(x - T x) - (y - T y)‖ ^ (2 : ℕ) ≤ ‖x - y‖ ^ (2 : ℕ) := by
      simpa using h x (by simp) y (by simp)
    have hres : (x - T x) - (y - T y) = (x - y) - (T x - T y) := by
      abel_nf
    rw [hres] at hxy
    have hnorm :
        ‖(x - y) - (T x - T y)‖ ^ (2 : ℕ) =
          ‖x - y‖ ^ (2 : ℕ) - 2 * ⟪x - y, T x - T y⟫_ℝ + ‖T x - T y‖ ^ (2 : ℕ) := by
      simpa [real_inner_comm] using norm_sub_sq_real (x - y) (T x - T y)
    rw [hnorm] at hxy
    have hxy' : ‖T x - T y‖ ^ (2 : ℕ) ≤ ⟪x - y, T x - T y⟫_ℝ := by
      nlinarith
    simpa [real_inner_comm] using hxy'
  · intro h x hx y hy
    have hxy : ‖T x - T y‖ ^ (2 : ℕ) ≤ ⟪T x - T y, x - y⟫_ℝ := h x y
    have hres : (x - T x) - (y - T y) = (x - y) - (T x - T y) := by
      abel_nf
    have hnorm :
        ‖(x - T x) - (y - T y)‖ ^ (2 : ℕ) =
          ‖x - y‖ ^ (2 : ℕ) - 2 * ⟪x - y, T x - T y⟫_ℝ + ‖T x - T y‖ ^ (2 : ℕ) := by
      rw [hres]
      simpa [real_inner_comm] using norm_sub_sq_real (x - y) (T x - T y)
    have hxy' : ‖T x - T y‖ ^ (2 : ℕ) ≤ ⟪x - y, T x - T y⟫_ℝ := by
      simpa [real_inner_comm] using hxy
    rw [hnorm]
    nlinarith [hxy']

/-- Soft thresholding at real level `ρ` scales `x` by `1 - ρ / ‖x‖` when `ρ < ‖x‖`
and sends `x` to zero when `‖x‖ ≤ ρ`. -/
noncomputable def softThresholder (ρ : ℝ) : H → H :=
  fun x ↦ if ρ < ‖x‖ then (1 - ρ / ‖x‖) • x else 0

/-- The soft thresholder at `x` equals `(1 - ρ / ‖x‖) • x` when `ρ < ‖x‖` and
equals zero when `‖x‖ ≤ ρ`. -/
-- Proof sketch: unfold `softThresholder`.
theorem softThresholder_apply (ρ : ℝ) (x : H) :
    softThresholder ρ x = if ρ < ‖x‖ then (1 - ρ / ‖x‖) • x else 0 := by
  -- The definition is already in the required form.
  rfl

/-- Relaxed radial hard thresholding at level `ρ` multiplies vectors of norm above `ρ`
by `α` and sends the other vectors to zero. -/
noncomputable def radialHardThreshold (ρ α : ℝ) : H → H :=
  fun x ↦ if ρ < ‖x‖ then α • x else 0

/-- The hard thresholder scales vectors outside the radius-`ρ` ball and vanishes inside. -/
-- Proof sketch: unfold `radialHardThreshold`.
theorem radialHardThreshold_apply (ρ α : ℝ) (x : H) :
    radialHardThreshold ρ α x = if ρ < ‖x‖ then α • x else 0 := by
  -- The definition is already in the required form.
  rfl

/-- Reflected soft thresholding at level `ρ` negates vectors of norm at most `ρ` and
scales vectors of larger norm by `1 - 2 * ρ / ‖x‖`. -/
noncomputable def reflectedSoftThreshold (ρ : ℝ) : H → H :=
  fun x ↦ if ρ < ‖x‖ then (1 - 2 * ρ / ‖x‖) • x else -x

/-- The reflected soft thresholder negates vectors of norm at most `ρ` and applies
the radial scaling formula outside that region. -/
-- Proof sketch: unfold `reflectedSoftThreshold`.
theorem reflectedSoftThreshold_apply (ρ : ℝ) (x : H) :
    reflectedSoftThreshold ρ x =
      if ρ < ‖x‖ then (1 - 2 * ρ / ‖x‖) • x else -x := by
  -- The definition is already in the required form.
  rfl

section

variable [CompleteSpace H]

private theorem projectionPoint_closedBall_zero_eq_radial_clip (ρ : ℝ) (hρ : 0 < ρ) (x : H) :
    projectionPoint (Metric.closedBall (0 : H) ρ)
        (isChebyshev_of_nonempty_isClosed_convex
          (Metric.nonempty_closedBall.mpr hρ.le)
          Metric.isClosed_closedBall
          (convex_closedBall (0 : H) ρ)) x =
      if ρ < ‖x‖ then (ρ / ‖x‖) • x else x := by
  let μ : PosReal := ⟨ρ, hρ⟩
  let C := Metric.closedBall (0 : H) ρ
  let p := radial_ball_clip μ x
  have hp : p ∈ projection_mapping C x := by
    change radial_ball_clip μ x ∈ projection_mapping (Metric.closedBall (0 : H) (μ : ℝ)) x
    rw [projection_mapping_closedBall_eq_singleton_radial_ball_clip μ x]
    exact Set.mem_singleton _
  have hpC : p ∈ C := mem_of_mem_projection_mapping hp
  have hC : Convex ℝ C := convex_closedBall (0 : H) ρ
  have hChebyshev : IsChebyshev C :=
    isChebyshev_of_nonempty_isClosed_convex
      (Metric.nonempty_closedBall.mpr hρ.le) Metric.isClosed_closedBall hC
  have hproj : p = projectionPoint C hChebyshev x := by
    refine (eq_projectionPoint_iff_mem_and_inner_sub_right_nonpos hChebyshev hC).mpr
      ⟨hpC, ?_⟩
    intro y hy
    rw [real_inner_comm]
    exact (mem_projection_mapping_iff_inner_le_zero C hC x hpC).mp hp y hy
  change projectionPoint C hChebyshev x = _
  rw [← hproj]
  by_cases hx : ρ < ‖x‖
  · simp [p, radial_ball_clip, μ, hx, not_le.mpr hx]
  · simp [p, radial_ball_clip, μ, hx, le_of_not_gt hx]

private theorem softThresholder_eq_sub_projection_closedBall (ρ : ℝ) (hρ : 0 < ρ) (x : H) :
    softThresholder ρ x =
      x -
        projectionPoint (Metric.closedBall (0 : H) ρ)
          (isChebyshev_of_nonempty_isClosed_convex
            (Metric.nonempty_closedBall.mpr hρ.le)
            (Metric.isClosed_closedBall : IsClosed (Metric.closedBall (0 : H) ρ))
            (convex_closedBall (0 : H) ρ)) x := by
  -- Split according to the textbook radial threshold.
  rw [softThresholder_apply, projectionPoint_closedBall_zero_eq_radial_clip ρ hρ x]
  by_cases hx : ρ < ‖x‖
  · -- Outside the ball, `x - P x` is exactly the residual radial factor.
    simp [hx]
    have hsub : x - (ρ / ‖x‖) • x = (1 - ρ / ‖x‖) • x := by
      calc
        x - (ρ / ‖x‖) • x = (1 : ℝ) • x - (ρ / ‖x‖) • x := by rw [one_smul]
        _ = (1 - ρ / ‖x‖) • x := by rw [sub_smul]
    simpa using hsub.symm
  · -- Inside the ball, the projector fixes `x`, so the residual vanishes.
    simp [hx]

end

/-- The reflected soft thresholder is the reflector `2T - Id` of the soft thresholder `T`
at the same level. -/
theorem reflectedSoftThreshold_eq_two_smul_sub (ρ : ℝ) (x : H) :
    reflectedSoftThreshold ρ x = (2 : ℝ) • softThresholder ρ x - x := by
  rw [reflectedSoftThreshold_apply, softThresholder_apply]
  by_cases hx : ρ < ‖x‖
  · rw [ite_eq_left hx, ite_eq_left hx]
    have hout :
        (2 : ℝ) • ((1 - ρ / ‖x‖) • x) - x = (1 - 2 * ρ / ‖x‖) • x := by
      calc
        (2 : ℝ) • ((1 - ρ / ‖x‖) • x) - x = (2 * (1 - ρ / ‖x‖)) • x - x := by
          rw [smul_smul]
        _ = (2 - 2 * ρ / ‖x‖) • x - x := by ring_nf
        _ = (1 - 2 * ρ / ‖x‖) • x := by
          calc
            (2 - 2 * ρ / ‖x‖) • x - x = (2 - 2 * ρ / ‖x‖) • x - (1 : ℝ) • x := by
              rw [one_smul]
            _ = ((2 - 2 * ρ / ‖x‖) - 1) • x := by rw [← sub_smul]
            _ = (1 - 2 * ρ / ‖x‖) • x := by ring_nf
    simpa using hout.symm
  · rw [ite_eq_right hx, ite_eq_right hx]
    simp

private theorem radialHardThreshold_fixed_iff (ρ α : ℝ) (hα1 : α < 1) (y : H) :
    radialHardThreshold ρ α y = y ↔ y = 0 := by
  constructor
  · intro hy
    by_cases hyρ : ρ < ‖y‖
    · -- On the outer branch the fixed-point equation forces `(α - 1) • y = 0`.
      have hscale : (α - 1) • y = 0 := by
        calc
          (α - 1) • y = α • y - y := by
            rw [sub_smul, one_smul]
          _ = radialHardThreshold ρ α y - y := by
            rw [radialHardThreshold_apply, ite_eq_left hyρ]
          _ = 0 := by
            rw [hy, sub_self]
      have hαne : α - 1 ≠ 0 := sub_ne_zero.mpr hα1.ne
      rcases smul_eq_zero.mp hscale with hzero | hyzero
      · exact False.elim (hαne hzero)
      · exact hyzero
    · -- On the inner branch the operator value is `0`.
      rw [radialHardThreshold_apply, ite_eq_right hyρ] at hy
      simpa using hy.symm
  · intro hy
    -- The origin is trivially fixed.
    rw [hy, radialHardThreshold_apply]
    simp

private theorem norm_radialHardThreshold_le (ρ α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (x : H) :
    ‖radialHardThreshold ρ α x‖ ≤ ‖x‖ := by
  by_cases hx : ρ < ‖x‖
  · -- Outside the ball, the operator just scales by a factor in `[0,1]`.
    rw [radialHardThreshold_apply, ite_eq_left hx]
    calc
      ‖α • x‖ = α * ‖x‖ := by
        rw [norm_smul, Real.norm_of_nonneg hα0]
      _ ≤ ‖x‖ := by
        nlinarith [norm_nonneg x]
  · -- Inside the ball, the operator vanishes.
    rw [radialHardThreshold_apply, ite_eq_right hx]
    simp

/-- In a complete real inner product space, the soft thresholder at a positive level is firmly
nonexpansive. -/
theorem softThresholder_firmlyNonexpansive [CompleteSpace H] (ρ : ℝ) (hρ : 0 < ρ) :
    FirmlyNonexpansiveOn (Set.univ : Set H) (softThresholder ρ : H → H) := by
  let C := Metric.closedBall (0 : H) ρ
  have hnonempty : C.Nonempty := Metric.nonempty_closedBall.mpr hρ.le
  have hclosed : IsClosed C := Metric.isClosed_closedBall
  have hconvex : Convex ℝ C := convex_closedBall (0 : H) ρ
  have hres : SubtypeFirmness.FirmlyNonexpansive (fun x : H ↦
      x - projectionPoint C (isChebyshev_of_nonempty_isClosed_convex hnonempty hclosed hconvex) x) :=
    (SubtypeFirmness.projectionPoint_residual_firm_and_reflected_lipschitz
      hnonempty hclosed hconvex).1
  have hEq : (softThresholder ρ : H → H) = fun x ↦
      x - projectionPoint C (isChebyshev_of_nonempty_isClosed_convex hnonempty hclosed hconvex) x :=
    funext (softThresholder_eq_sub_projection_closedBall ρ hρ)
  rw [hEq]
  exact firmlyNonexpansiveOn_univ_iff.mpr
    (SubtypeFirmness.firmlyNonexpansive_iff_norm_sq_le_inner.mp hres)

-- Proof sketch: show that the only fixed point is `0`, then use `‖radialHardThreshold ρ α x‖ ≤ ‖x‖`
-- for `0 < α < 1` to verify the defining inequality relative to fixed points.
/-- For `0 < α < 1`, relaxed radial hard thresholding is quasinonexpansive at every
real threshold. -/
theorem radialHardThreshold_quasinonexpansive (ρ α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    QuasinonexpansiveOn (Set.univ : Set H) (radialHardThreshold ρ α : H → H) := by
  rw [quasinonexpansiveOn_iff]
  intro x _ y hy
  have hy_zero : y = 0 :=
    (radialHardThreshold_fixed_iff ρ α hα1 y).mp (mem_fixedPointSetOn_iff.mp hy).2
  -- The unique fixed point is `0`, so the norm estimate closes the proof.
  simpa [hy_zero] using
    norm_radialHardThreshold_le ρ α hα0.le hα1.le x

-- Proof sketch: compare points on opposite sides of the sphere `‖x‖ = ρ`; the jump
-- discontinuity of `radialHardThreshold ρ α` prevents any `1`-Lipschitz bound when `0 < α < 1`.
/-- In a nontrivial real inner product space, relaxed radial hard thresholding at a
positive level fails to be nonexpansive for `0 < α < 1`. -/
theorem radialHardThreshold_not_nonexpansive [Nontrivial H]
    (ρ α : ℝ) (hρ : 0 < ρ) (hα0 : 0 < α) (hα1 : α < 1) :
    ¬ LipschitzWith 1 (radialHardThreshold ρ α : H → H) := by
  intro hLip
  obtain ⟨u, hu⟩ := exists_norm_eq H hρ.le
  let v : H := (1 + α / 2) • u
  have hcoef_pos : 0 < 1 + α / 2 := by
    nlinarith [hα0]
  have hv_branch : ρ < ‖v‖ := by
    dsimp [v]
    rw [norm_smul, Real.norm_of_nonneg hcoef_pos.le, hu]
    nlinarith [hρ, hα0]
  have hu_branch : ¬ ρ < ‖u‖ := by
    rw [hu]
    exact lt_irrefl ρ
  have hTu : radialHardThreshold ρ α u = 0 := by
    rw [radialHardThreshold_apply, ite_eq_right hu_branch]
  have hTv : radialHardThreshold ρ α v = α • v := by
    rw [radialHardThreshold_apply, ite_eq_left hv_branch]
  have hdist := hLip.dist_le_mul u v
  -- The chosen radial pair crosses the threshold, so the operator jump is too large.
  rw [NNReal.coe_one, one_mul, hTu, hTv, dist_eq_norm, dist_eq_norm] at hdist
  dsimp [v] at hdist ⊢
  rw [zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg hα0.le, norm_smul,
    Real.norm_of_nonneg hcoef_pos.le, hu] at hdist
  have hvu : v - u = (α / 2) • u := by
    calc
      v - u = (1 + α / 2) • u - (1 : ℝ) • u := by
        dsimp [v]
        rw [one_smul]
      _ = ((1 + α / 2) - 1) • u := by rw [← sub_smul]
      _ = (α / 2) • u := by ring_nf
  have huv : u - v = -((α / 2) • u) := by
    rw [show u - v = -(v - u) by abel_nf, hvu]
  rw [huv, norm_neg, norm_smul, Real.norm_of_nonneg (by nlinarith [hα0]), hu] at hdist
  ring_nf at hdist
  nlinarith [hρ, hα0, hα1, hdist]

-- Proof sketch: choose a nonzero vector inside the radius-`ρ` ball and compare it with a fixed
-- point on the sphere of radius `2ρ`; the quasinonexpansive inequality fails when `α = 1`.
/-- In a nontrivial real inner product space, radial hard thresholding at a positive
level fails to be quasinonexpansive at relaxation `α = 1`. -/
theorem radialHardThreshold_not_quasinonexpansive_at_one [Nontrivial H] (ρ : ℝ) (hρ : 0 < ρ) :
    ¬ QuasinonexpansiveOn (Set.univ : Set H) (radialHardThreshold ρ 1 : H → H) := by
  intro hQ
  rw [quasinonexpansiveOn_iff] at hQ
  obtain ⟨x, hx⟩ := exists_norm_eq H (show 0 ≤ ρ / 2 by positivity)
  let y : H := (4 : ℝ) • x
  have hx_branch : ¬ ρ < ‖x‖ := by
    rw [hx]
    nlinarith [hρ]
  have hy_branch : ρ < ‖y‖ := by
    dsimp [y]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), hx]
    nlinarith [hρ]
  have hTx : radialHardThreshold ρ 1 x = 0 := by
    rw [radialHardThreshold_apply, ite_eq_right hx_branch]
  have hTy : radialHardThreshold ρ 1 y = y := by
    rw [radialHardThreshold_apply, ite_eq_left hy_branch]
    simp [y]
  have hineq := hQ x (Set.mem_univ x) y (mem_fixedPointSetOn_iff.mpr ⟨Set.mem_univ y, hTy⟩)
  -- The inside-ball point and the fixed point at radius `2ρ` violate quasinonexpansiveness.
  rw [hTx] at hineq
  dsimp [y] at hineq ⊢
  rw [zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), hx] at hineq
  have hxy : x - y = (-3 : ℝ) • x := by
    calc
      x - y = (1 : ℝ) • x - (4 : ℝ) • x := by
        dsimp [y]
        rw [one_smul]
      _ = ((1 : ℝ) - 4) • x := by rw [← sub_smul]
      _ = (-3 : ℝ) • x := by norm_num
  rw [hxy, norm_smul, hx] at hineq
  norm_num at hineq
  nlinarith [hρ]

/-- In a complete real inner product space, the reflected soft thresholder at a positive
level is nonexpansive. -/
theorem reflectedSoftThreshold_nonexpansive [CompleteSpace H] (ρ : ℝ) (hρ : 0 < ρ) :
    LipschitzWith 1 (reflectedSoftThreshold ρ : H → H) := by
  have hsoft : SubtypeFirmness.FirmlyNonexpansive (softThresholder ρ : H → H) :=
    SubtypeFirmness.firmlyNonexpansive_iff_norm_sq_le_inner.mpr
      (firmlyNonexpansiveOn_univ_iff.mp (softThresholder_firmlyNonexpansive ρ hρ))
  rw [show (reflectedSoftThreshold ρ : H → H) = (fun x ↦ (2 : ℝ) • softThresholder ρ x - x) from
    funext (reflectedSoftThreshold_eq_two_smul_sub ρ)]
  exact SubtypeFirmness.firmlyNonexpansive_iff_lipschitzWith_reflection.mp hsoft

-- Proof sketch: test the firm inequality on antipodal points with norm `ρ`; the inequality from
-- firm nonexpansiveness fails on this boundary configuration.
/-- In a nontrivial real inner product space, the reflected soft thresholder at a positive
level fails to be firmly nonexpansive. -/
theorem reflectedSoftThreshold_not_firmlyNonexpansive [Nontrivial H] (ρ : ℝ) (hρ : 0 < ρ) :
    ¬ FirmlyNonexpansiveOn (Set.univ : Set H) (reflectedSoftThreshold ρ : H → H) := by
  intro hFirm
  rw [firmlyNonexpansiveOn_univ_iff] at hFirm
  obtain ⟨u, hu⟩ := exists_norm_eq H hρ.le
  have hu_branch : ¬ ρ < ‖u‖ := by
    rw [hu]
    exact lt_irrefl ρ
  have hv_branch : ¬ ρ < ‖-u‖ := by
    rw [norm_neg, hu]
    exact lt_irrefl ρ
  have hTu : reflectedSoftThreshold ρ u = -u := by
    rw [reflectedSoftThreshold_apply, ite_eq_right hu_branch]
  have hTv : reflectedSoftThreshold ρ (-u) = u := by
    rw [reflectedSoftThreshold_apply, ite_eq_right hv_branch]
    simp
  have hineq := hFirm u (-u)
  -- On antipodal boundary points the firm inequality becomes impossible.
  rw [hTu, hTv] at hineq
  have hleft : -u - u = (-2 : ℝ) • u := by
    calc
      -u - u = (-u) + (-u) := by simp [sub_eq_add_neg]
      _ = (-1 : ℝ) • u + (-1 : ℝ) • u := by simp
      _ = (-2 : ℝ) • u := by
        rw [← add_smul]
        norm_num
  have hright : u - (-u) = (2 : ℝ) • u := by
    calc
      u - (-u) = u + u := by simp
      _ = (2 : ℝ) • u := by rw [two_smul]
  rw [hleft, hright, norm_smul, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hu, pow_two] at hineq
  norm_num at hineq
  nlinarith [hρ]

end

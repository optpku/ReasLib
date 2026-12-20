/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.Gradient.Hessian.Lipschitz
public import ReasLib.Analysis.Convergence.GeometricRate
public import ReasLib.Optimization.Algorithms.GradientDescent.Iteration
import ReasLib.Analysis.Convergence.QuadraticRecurrence
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local convergence with a Lipschitz Hessian

Suppose the Hessian is globally `M`-Lipschitz and its quadratic form at a
stationary point is bounded below by `μ` and above by `L` times the squared
norm. A gradient step of size `2 / (L + μ)` gives a distance bound with a
linear term from the Hessian and a quadratic term from the Taylor remainder.

Starting at distance less than `2 μ / M` keeps the iterates within that radius
and gives geometric decay with factor `1 - 2 μ / (L + 3 μ)`.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization* (2004), Chapter 1.
-/

public section

open scoped Gradient

noncomputable section

universe u

namespace GradientDescent

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {μ L : ℝ} {M : NNRealˣ}
variable {f : E → ℝ} {xStar x0 : E}

private abbrev trajectoryDistance (μ L : ℝ) (f : E → ℝ) (xStar x0 : E) (k : ℕ) : ℝ :=
  ‖gradient_method f (fun _ ↦ 2 / (L + μ)) x0 k - xStar‖

private abbrev scaledDistance (μ L : ℝ) (M : NNRealˣ) (f : E → ℝ) (xStar x0 : E)
    (k : ℕ) : ℝ :=
  ((M : ℝ) / (L + μ)) * trajectoryDistance μ L f xStar x0 k

private abbrev radiusGap (μ L : ℝ) (M : NNRealˣ) (f : E → ℝ) (xStar x0 : E)
    (k : ℕ) : ℝ :=
  let distance := trajectoryDistance μ L f xStar x0 k
  distance / (2 * μ / (M : ℝ) - distance)

/-- Any nonzero displacement satisfying the Hessian quadratic bounds
forces the local curvature parameters to satisfy `μ ≤ L`. -/
private lemma mu_le_L_of_nonzero_displacement
    (hess_lower : ∀ z : E, μ * ‖z‖ ^ (2 : ℕ) ≤ inner ℝ (hessian f xStar z) z)
    (hess_upper : ∀ z : E, inner ℝ (hessian f xStar z) z ≤ L * ‖z‖ ^ (2 : ℕ))
    {x : E} (hx : x ≠ xStar) :
    μ ≤ L := by
  -- Evaluate the two quadratic-form bounds on the same nonzero displacement.
  have hnorm_pos : 0 < ‖x - xStar‖ := by
    exact norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hsq_pos : 0 < ‖x - xStar‖ ^ (2 : ℕ) := by
    positivity
  exact le_of_mul_le_mul_right
    ((hess_lower (x - xStar)).trans (hess_upper (x - xStar))) hsq_pos

/-- For a Lipschitz Hessian with quadratic bounds `0 < μ ≤ L`, the linearized step of size
`2 / (L + μ)` has operator norm at most `(L - μ) / (L + μ)`. -/
private lemma shifted_hessian_norm_le
    (hf : f ∈ Set.ofPred (HasLipschitzContinuousHessian (M : NNReal)))
    (hess_lower : ∀ z : E, μ * ‖z‖ ^ (2 : ℕ) ≤ inner ℝ (hessian f xStar z) z)
    (hess_upper : ∀ z : E, inner ℝ (hessian f xStar z) z ≤ L * ‖z‖ ^ (2 : ℕ))
    (hμ : 0 < μ) (hμL : μ ≤ L) :
    ‖((1 : E →L[ℝ] E) - (2 / (L + μ) : ℝ) • hessian f xStar)‖ ≤ (L - μ) / (L + μ) := by
  have hLμ : 0 < L + μ := by
    nlinarith
  have hcoeff_nonneg : 0 ≤ (L - μ) / (L + μ) := by
    exact div_nonneg (sub_nonneg.mpr hμL) hLμ.le
  let B : E →L[ℝ] E := (1 : E →L[ℝ] E) - (2 / (L + μ) : ℝ) • hessian f xStar
  have hB_symm : B.IsSymmetric := by
    have hH_symm : (hessian f xStar).IsSymmetric := by
      exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
        (hessian_isSelfAdjoint (hf.contDiff.contDiffAt : ContDiffAt ℝ 2 f xStar))
    have hId_symm : (1 : E →L[ℝ] E).IsSymmetric := by
      intro z w
      simp
    have hstep_hessian_symm : ((2 / (L + μ)) • hessian f xStar).IsSymmetric := by
      intro z w
      simpa [smul_apply, inner_smul_left, inner_smul_right] using
        congrArg (fun t : ℝ ↦ (2 / (L + μ)) * t) (hH_symm z w)
    -- The identity and the Hessian are symmetric, so their affine combination is symmetric.
    exact hId_symm.sub hstep_hessian_symm
  have hbound :
      ∀ z : E, |B.rayleighQuotient z| ≤ (L - μ) / (L + μ) := by
    intro z
    by_cases hz : z = 0
    · simpa [hz] using hcoeff_nonneg
    · have hnorm_sq_pos : 0 < ‖z‖ ^ (2 : ℕ) := by
        positivity
      have hupper :
          inner ℝ (B z) z ≤ ((L - μ) / (L + μ)) * ‖z‖ ^ (2 : ℕ) := by
        have hquad := hess_lower z
        have hstep_nonneg : 0 ≤ (2 / (L + μ)) := by
          positivity
        -- The strong-convexity lower bound controls the upper side of the shifted map.
        have hrewrite :
            inner ℝ (B z) z =
              ‖z‖ ^ (2 : ℕ) - (2 / (L + μ)) * inner ℝ (hessian f xStar z) z := by
          simp [B, inner_sub_left, inner_smul_left, inner_self_eq_norm_sq_to_K]
        rw [hrewrite]
        have hscaled_quad :
            (2 / (L + μ)) * (μ * ‖z‖ ^ (2 : ℕ))
              ≤ (2 / (L + μ)) * inner ℝ (hessian f xStar z) z :=
          mul_le_mul_of_nonneg_left hquad hstep_nonneg
        have hlin :
            ‖z‖ ^ (2 : ℕ) - (2 / (L + μ)) * inner ℝ (hessian f xStar z) z
              ≤ ‖z‖ ^ (2 : ℕ) - (2 / (L + μ)) * (μ * ‖z‖ ^ (2 : ℕ)) := by
          linarith
        calc
          ‖z‖ ^ (2 : ℕ) - (2 / (L + μ)) * inner ℝ (hessian f xStar z) z
              ≤ ‖z‖ ^ (2 : ℕ) - (2 / (L + μ)) * (μ * ‖z‖ ^ (2 : ℕ)) := hlin
          _ = ((L - μ) / (L + μ)) * ‖z‖ ^ (2 : ℕ) := by
              field_simp [hLμ.ne']
              ring
      have hlower :
          -(((L - μ) / (L + μ)) * ‖z‖ ^ (2 : ℕ)) ≤ inner ℝ (B z) z := by
        have hquad := hess_upper z
        have hstep_nonneg : 0 ≤ (2 / (L + μ)) := by
          positivity
        -- The smoothness upper bound controls the lower side of the shifted map.
        have hrewrite :
            inner ℝ (B z) z =
              ‖z‖ ^ (2 : ℕ) - (2 / (L + μ)) * inner ℝ (hessian f xStar z) z := by
          simp [B, inner_sub_left, inner_smul_left, inner_self_eq_norm_sq_to_K]
        rw [hrewrite]
        have hscaled_quad :
            (2 / (L + μ)) * inner ℝ (hessian f xStar z) z
              ≤ (2 / (L + μ)) * (L * ‖z‖ ^ (2 : ℕ)) :=
          mul_le_mul_of_nonneg_left hquad hstep_nonneg
        have hlin :
            ‖z‖ ^ (2 : ℕ) - (2 / (L + μ)) * (L * ‖z‖ ^ (2 : ℕ))
              ≤ ‖z‖ ^ (2 : ℕ) - (2 / (L + μ)) * inner ℝ (hessian f xStar z) z := by
          linarith
        calc
          -(((L - μ) / (L + μ)) * ‖z‖ ^ (2 : ℕ))
              = ‖z‖ ^ (2 : ℕ) - (2 / (L + μ)) * (L * ‖z‖ ^ (2 : ℕ)) := by
                field_simp [hLμ.ne']
                ring
          _ ≤ ‖z‖ ^ (2 : ℕ) - (2 / (L + μ)) * inner ℝ (hessian f xStar z) z := hlin
      have habs :
          |inner ℝ (B z) z| ≤ ((L - μ) / (L + μ)) * ‖z‖ ^ (2 : ℕ) := by
        exact abs_le.mpr ⟨hlower, hupper⟩
      rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply]
      have hgoal :
          |inner ℝ (B z) z| / ‖z‖ ^ (2 : ℕ) ≤ (L - μ) / (L + μ) := by
        exact (div_le_iff₀ hnorm_sq_pos).2 <| by
          simpa [mul_comm, mul_left_comm, mul_assoc] using habs
      simpa [abs_div, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)] using hgoal
  -- The Rayleigh-quotient description of the norm closes the operator estimate.
  rw [ContinuousLinearMap.norm_eq_iSup_rayleighQuotient B hB_symm]
  exact ciSup_le hbound

/-- For a globally `M`-Lipschitz Hessian with quadratic bounds `0 < μ ≤ L` at a
stationary point, a gradient step of size `2 / (L + μ)` maps distance `r` to a distance
at most `((L - μ + M * r) / (L + μ)) * r`. -/
theorem step_distance_le_of_lipschitz_hessian
    (hf : f ∈ Set.ofPred (HasLipschitzContinuousHessian (M : NNReal)))
    (hess_lower : ∀ z : E, μ * ‖z‖ ^ (2 : ℕ) ≤ inner ℝ (hessian f xStar z) z)
    (hess_upper : ∀ z : E, inner ℝ (hessian f xStar z) z ≤ L * ‖z‖ ^ (2 : ℕ))
    (hgradStar : ∇ f xStar = 0)
    (hμ : 0 < μ) (hμL : μ ≤ L)
    (x : E) :
    ‖(x - (2 / (L + μ) : ℝ) • ∇ f x) - xStar‖
      ≤ (((L - μ) + (M : ℝ) * ‖x - xStar‖) / (L + μ)) * ‖x - xStar‖ := by
  have hLμ : 0 < L + μ := by
    nlinarith
  have hstep_nonneg : 0 ≤ (2 / (L + μ)) := by
    positivity
  let d : E := x - xStar
  have hdev :=
    HasLipschitzContinuousHessian.gradient_remainder_le
      (hf := hf) xStar x
  have hrewrite :
      (x - (2 / (L + μ)) • ∇ f x) - xStar =
        (((1 : E →L[ℝ] E) - (2 / (L + μ) : ℝ) • hessian f xStar) d) -
          (2 / (L + μ)) • (∇ f x - ∇ f xStar - hessian f xStar d) := by
    -- Expand the one-step map around `xStar` into the linearized part plus the Hessian remainder.
    dsimp [d]
    rw [hgradStar]
    simp [sub_apply, smul_sub] <;> abel
  calc
    ‖(x - (2 / (L + μ) : ℝ) • ∇ f x) - xStar‖
        = ‖(((1 : E →L[ℝ] E) - (2 / (L + μ) : ℝ) • hessian f xStar) d) -
            (2 / (L + μ)) • (∇ f x - ∇ f xStar - hessian f xStar d)‖ := by
            rw [hrewrite]
    _ ≤ ‖(((1 : E →L[ℝ] E) - (2 / (L + μ) : ℝ) • hessian f xStar) d)‖ +
          ‖(2 / (L + μ)) • (∇ f x - ∇ f xStar - hessian f xStar d)‖ := norm_sub_le _ _
    _ ≤ ‖((1 : E →L[ℝ] E) - (2 / (L + μ) : ℝ) • hessian f xStar)‖ * ‖d‖ +
          ‖(2 / (L + μ)) • (∇ f x - ∇ f xStar - hessian f xStar d)‖ := by
            exact add_le_add (ContinuousLinearMap.le_opNorm _ _) le_rfl
    _ ≤ ((L - μ) / (L + μ)) * ‖d‖ +
          (2 / (L + μ)) * ‖∇ f x - ∇ f xStar - hessian f xStar d‖ := by
            rw [norm_smul, Real.norm_of_nonneg hstep_nonneg]
            gcongr
            exact shifted_hessian_norm_le
              (hf := hf) (hess_lower := hess_lower) (hess_upper := hess_upper)
              hμ hμL
    _ ≤ ((L - μ) / (L + μ)) * ‖d‖ +
          (2 / (L + μ)) * (((M : ℝ) / 2) * ‖d‖ ^ (2 : ℕ)) := by
            have hmul :
                (2 / (L + μ)) * ‖∇ f x - ∇ f xStar - hessian f xStar d‖
                  ≤ (2 / (L + μ)) * (((M : ℝ) / 2) * ‖d‖ ^ (2 : ℕ)) := by
              exact mul_le_mul_of_nonneg_left (by simpa [d] using hdev) hstep_nonneg
            linarith
    _ = (((L - μ) + (M : ℝ) * ‖x - xStar‖) / (L + μ)) * ‖x - xStar‖ := by
          dsimp [d]
          field_simp [hLμ.ne'] <;> ring

/-- The trajectory distances satisfy a quadratic recurrence
with coefficient `((L - μ) + M r_k) / (L + μ)`. -/
private lemma gradient_traj_distance_recurrence
    (hf : f ∈ Set.ofPred (HasLipschitzContinuousHessian (M : NNReal)))
    (hess_lower : ∀ z : E, μ * ‖z‖ ^ (2 : ℕ) ≤ inner ℝ (hessian f xStar z) z)
    (hess_upper : ∀ z : E, inner ℝ (hessian f xStar z) z ≤ L * ‖z‖ ^ (2 : ℕ))
    (hgradStar : ∇ f xStar = 0)
    (hμ : 0 < μ) (hμL : μ ≤ L)
    (k : ℕ) :
    (trajectoryDistance μ L f xStar x0 (k + 1)) ≤
        (((L - μ) + (M : ℝ) * trajectoryDistance μ L f xStar x0 k) / (L + μ)) * trajectoryDistance μ L f xStar x0 k := by
  -- Specialize the one-step bound at the current gradient-method iterate.
  simpa [trajectoryDistance, gradient_method_succ] using
    step_distance_le_of_lipschitz_hessian
      (hf := hf) (hess_lower := hess_lower) (hess_upper := hess_upper)
      (hgradStar := hgradStar) hμ hμL (gradient_method f (fun _ ↦ 2 / (L + μ)) x0 k)

/-- Starting inside the local radius `2 * μ / M` keeps every
subsequent gradient iterate strictly inside the same radius. -/
private lemma gradient_traj_strict_radius_invariant
    (hf : f ∈ Set.ofPred (HasLipschitzContinuousHessian (M : NNReal)))
    (hess_lower : ∀ z : E, μ * ‖z‖ ^ (2 : ℕ) ≤ inner ℝ (hessian f xStar z) z)
    (hess_upper : ∀ z : E, inner ℝ (hessian f xStar z) z ≤ L * ‖z‖ ^ (2 : ℕ))
    (hgradStar : ∇ f xStar = 0)
    (h0 : trajectoryDistance μ L f xStar x0 0 < (2 * μ / (M : ℝ)))
    (hμ : 0 < μ) (hμL : μ ≤ L) :
    ∀ k : ℕ, trajectoryDistance μ L f xStar x0 k < (2 * μ / (M : ℝ)) := by
  have hLμ : 0 < L + μ := by
    nlinarith
  have hM : 0 < (M : ℝ) := by
    exact_mod_cast (show 0 < (M : NNReal) from by
      exact pos_iff_ne_zero.mpr (Units.ne_zero M))
  intro k
  induction k with
  | zero =>
      exact h0
  | succ k ih =>
      have hMr_lt : (M : ℝ) * trajectoryDistance μ L f xStar x0 k < 2 * μ := by
        -- The inductive radius bound keeps the recurrence coefficient below one.
        have hmul : trajectoryDistance μ L f xStar x0 k * (M : ℝ) < 2 * μ := by
          exact (lt_div_iff₀ hM).mp ih
        simpa [mul_comm] using hmul
      have hcoeff_lt_one : (((L - μ) + (M : ℝ) * trajectoryDistance μ L f xStar x0 k) / (L + μ)) < 1 := by
        have hnumer_lt : (L - μ) + (M : ℝ) * trajectoryDistance μ L f xStar x0 k < L + μ := by
          nlinarith
        have hdiv :
            (((L - μ) + (M : ℝ) * trajectoryDistance μ L f xStar x0 k) / (L + μ)) < (L + μ) / (L + μ) := by
          exact (div_lt_div_iff_of_pos_right hLμ).2 hnumer_lt
        simpa [hLμ.ne'] using hdiv
      calc
        (trajectoryDistance μ L f xStar x0 (k + 1)) ≤
            (((L - μ) + (M : ℝ) * trajectoryDistance μ L f xStar x0 k) / (L + μ)) * trajectoryDistance μ L f xStar x0 k := by
          exact gradient_traj_distance_recurrence
            (hf := hf) (hess_lower := hess_lower) (hess_upper := hess_upper)
            (hgradStar := hgradStar) hμ hμL k
        _ ≤ trajectoryDistance μ L f xStar x0 k := by
          have hrk_nonneg : 0 ≤ trajectoryDistance μ L f xStar x0 k := norm_nonneg _
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right hcoeff_lt_one.le hrk_nonneg
        _ < (2 * μ / (M : ℝ)) := ih

/-- Inside the invariant region `r_k < 2 * μ / M`, the scaled
distance variable stays below `q = 2 * μ / (L + μ)`. -/
private lemma gradient_traj_scaled_lt_q_of_radius_lt
    (hμ : 0 < μ) (hμL : μ ≤ L)
    {k : ℕ} (hrk_lt : trajectoryDistance μ L f xStar x0 k < (2 * μ / (M : ℝ))) :
    scaledDistance μ L M f xStar x0 k < (2 * μ / (L + μ)) := by
  have hLμ : 0 < L + μ := by
    nlinarith
  have hM : 0 < (M : ℝ) := by
    exact_mod_cast (show 0 < (M : NNReal) from by
      exact pos_iff_ne_zero.mpr (Units.ne_zero M))
  have hMr_lt : (M : ℝ) * trajectoryDistance μ L f xStar x0 k < 2 * μ := by
    -- Clearing the positive denominator `M` converts the radius bound into the scaled bound.
    have hmul : trajectoryDistance μ L f xStar x0 k * (M : ℝ) < 2 * μ := by
      exact (lt_div_iff₀ hM).mp hrk_lt
    simpa [mul_comm] using hmul
  -- Divide the same numerator inequality by the positive factor `L + μ`.
  have hscaled :
      scaledDistance μ L M f xStar x0 k = ((M : ℝ) * trajectoryDistance μ L f xStar x0 k) / (L + μ) := by
    dsimp [scaledDistance]
    ring
  rw [hscaled]
  exact (div_lt_div_iff_of_pos_right hLμ).2 hMr_lt

/-- The ratio of distance to the remaining radius can be rewritten in terms of the scaled
distance variable. -/
private lemma gradient_traj_gap_eq_scaled_div_q_sub_scaled
    (hμ : 0 < μ) (hμL : μ ≤ L)
    {k : ℕ} (hrk_lt : trajectoryDistance μ L f xStar x0 k < (2 * μ / (M : ℝ))) :
    radiusGap μ L M f xStar x0 k = scaledDistance μ L M f xStar x0 k /
        ((2 * μ / (L + μ)) - scaledDistance μ L M f xStar x0 k) := by
  have hLμ : 0 < L + μ := by
    nlinarith
  have hM_ne : (M : ℝ) ≠ 0 := by
    exact_mod_cast (show (M : NNReal) ≠ 0 from by
      exact Units.ne_zero M)
  have hscaled_lt_q :=
    gradient_traj_scaled_lt_q_of_radius_lt (hμ := hμ) (hμL := hμL) hrk_lt
  have hgap_den : (2 * μ / (M : ℝ)) - trajectoryDistance μ L f xStar x0 k ≠ 0 := sub_ne_zero.mpr hrk_lt.ne.symm
  have hscaled_den : (2 * μ / (L + μ)) - scaledDistance μ L M f xStar x0 k ≠ 0 := sub_ne_zero.mpr hscaled_lt_q.ne.symm
  -- Both sides reduce to the same rational expression in `r_k`.
  change trajectoryDistance μ L f xStar x0 k / ((2 * μ / (M : ℝ)) - trajectoryDistance μ L f xStar x0 k) =
      (((M : ℝ) / (L + μ)) * trajectoryDistance μ L f xStar x0 k) /
          ((2 * μ / (L + μ)) - ((M : ℝ) / (L + μ)) * trajectoryDistance μ L f xStar x0 k)
  field_simp [hLμ.ne', hM_ne, hgap_den, hscaled_den] <;> ring

/-- The scaled radius recurrence is exactly
`a_{k+1} ≤ (1 - q + a_k) a_k`. -/
private lemma gradient_traj_scaled_recurrence
    (hf : f ∈ Set.ofPred (HasLipschitzContinuousHessian (M : NNReal)))
    (hess_lower : ∀ z : E, μ * ‖z‖ ^ (2 : ℕ) ≤ inner ℝ (hessian f xStar z) z)
    (hess_upper : ∀ z : E, inner ℝ (hessian f xStar z) z ≤ L * ‖z‖ ^ (2 : ℕ))
    (hgradStar : ∇ f xStar = 0)
    (hμ : 0 < μ) (hμL : μ ≤ L)
    (k : ℕ) :
    (scaledDistance μ L M f xStar x0 (k + 1)) ≤
        (1 - (2 * μ / (L + μ)) + scaledDistance μ L M f xStar x0 k) * scaledDistance μ L M f xStar x0 k := by
  have hLμ : 0 < L + μ := by
    nlinarith
  have hM : 0 < (M : ℝ) := by
    exact_mod_cast (show 0 < (M : NNReal) from by
      exact pos_iff_ne_zero.mpr (Units.ne_zero M))
  have hscale_nonneg : 0 ≤ (M : ℝ) / (L + μ) := by
    positivity
  have hraw :
      ((M : ℝ) / (L + μ)) * (trajectoryDistance μ L f xStar x0 (k + 1)) ≤
        ((M : ℝ) / (L + μ)) *
          ((((L - μ) + (M : ℝ) * trajectoryDistance μ L f xStar x0 k) /
              (L + μ)) * trajectoryDistance μ L f xStar x0 k) :=
    mul_le_mul_of_nonneg_left
      (gradient_traj_distance_recurrence
        (hf := hf) (hess_lower := hess_lower) (hess_upper := hess_upper)
        (hgradStar := hgradStar) hμ hμL k)
      hscale_nonneg
  -- Multiply the distance recurrence by `M / (L + μ)` and rewrite into the scaled variable.
  calc
    (scaledDistance μ L M f xStar x0 (k + 1)) =
        ((M : ℝ) / (L + μ)) * (trajectoryDistance μ L f xStar x0 (k + 1)) := by
      rfl
    _ ≤ ((M : ℝ) / (L + μ)) *
        ((((L - μ) + (M : ℝ) * trajectoryDistance μ L f xStar x0 k) /
            (L + μ)) * trajectoryDistance μ L f xStar x0 k) := hraw
    _ = (1 - (2 * μ / (L + μ)) + scaledDistance μ L M f xStar x0 k) * scaledDistance μ L M f xStar x0 k := by
      dsimp [scaledDistance]
      field_simp [hLμ.ne', hM.ne'] <;> ring

/-- The scalar gap-rate parameter `q / (1 + q)` is exactly the
displayed rate `2 * μ / (L + 3 * μ)`. -/
private lemma local_gap_rate_eq_rate
    (hμ : 0 < μ) (hμL : μ ≤ L) :
    (2 * μ / (L + μ)) / (1 + (2 * μ / (L + μ))) = (2 * μ / (L + 3 * μ)) := by
  have hLμ : L + μ ≠ 0 := by
    nlinarith
  have hL3μ : L + 3 * μ ≠ 0 := by
    nlinarith
  -- Expand `q` and `rate`, then clear the common positive denominators.
  change (2 * μ / (L + μ)) / (1 + 2 * μ / (L + μ)) = 2 * μ / (L + 3 * μ)
  have hden : 1 + 2 * μ / (L + μ) ≠ 0 := by
    have hpos : 0 < L + μ := by linarith
    positivity
  field_simp [hLμ, hL3μ, hden] <;> ring

/-- The gap ratio contracts by the factor `1 / (1 + q)` at each
gradient step. -/
private lemma gradient_traj_gap_step_bound
    (hf : f ∈ Set.ofPred (HasLipschitzContinuousHessian (M : NNReal)))
    (hess_lower : ∀ z : E, μ * ‖z‖ ^ (2 : ℕ) ≤ inner ℝ (hessian f xStar z) z)
    (hess_upper : ∀ z : E, inner ℝ (hessian f xStar z) z ≤ L * ‖z‖ ^ (2 : ℕ))
    (hgradStar : ∇ f xStar = 0)
    (h0 : trajectoryDistance μ L f xStar x0 0 < (2 * μ / (M : ℝ)))
    (hμ : 0 < μ) (hμL : μ ≤ L)
    (k : ℕ) :
    (radiusGap μ L M f xStar x0 (k + 1)) ≤ radiusGap μ L M f xStar x0 k / (1 + (2 * μ / (L + μ))) := by
  have hLμ : 0 < L + μ := by
    nlinarith
  have hq_nonneg : 0 ≤ (2 * μ / (L + μ)) := by
    positivity
  have hradius_lt := gradient_traj_strict_radius_invariant
    (hf := hf) (hess_lower := hess_lower) (hess_upper := hess_upper)
    (hgradStar := hgradStar) h0 hμ hμL
  have hscaled_k_lt_q :=
    gradient_traj_scaled_lt_q_of_radius_lt (hμ := hμ) (hμL := hμL) (hradius_lt k)
  have hscaled_succ_nonneg : 0 ≤ (scaledDistance μ L M f xStar x0 (k + 1)) := by
    have hscale_nonneg : 0 ≤ (M : ℝ) / (L + μ) := by
      positivity
    exact mul_nonneg hscale_nonneg (norm_nonneg _)
  -- Rewrite both gap terms using the scaled distances.
  calc
    (radiusGap μ L M f xStar x0 (k + 1)) =
        (scaledDistance μ L M f xStar x0 (k + 1)) / ((2 * μ / (L + μ)) - (scaledDistance μ L M f xStar x0 (k + 1))) := by
      exact gradient_traj_gap_eq_scaled_div_q_sub_scaled
        (hμ := hμ) (hμL := hμL) (hradius_lt (k + 1))
    _ ≤ ((scaledDistance μ L M f xStar x0 k) /
        ((2 * μ / (L + μ)) - scaledDistance μ L M f xStar x0 k)) / (1 + (2 * μ / (L + μ))) := by
      exact Real.div_gap_le_of_quadratic_step
        hq_nonneg
        (by dsimp [scaledDistance, trajectoryDistance]; positivity)
        hscaled_k_lt_q
        hscaled_succ_nonneg
        (gradient_traj_scaled_recurrence
          (hf := hf) (hess_lower := hess_lower) (hess_upper := hess_upper)
          (hgradStar := hgradStar) hμ hμL k)
    _ = radiusGap μ L M f xStar x0 k / (1 + (2 * μ / (L + μ))) := by
      rw [gradient_traj_gap_eq_scaled_div_q_sub_scaled
        (hμ := hμ) (hμL := hμL) (hradius_lt k)]

/-- The ratio of distance to the remaining radius has geometric rate
`q / (1 + q)` with initial constant `gap 0`. -/
private lemma gradient_traj_gap_geometric_rate
    (hf : f ∈ Set.ofPred (HasLipschitzContinuousHessian (M : NNReal)))
    (hess_lower : ∀ z : E, μ * ‖z‖ ^ (2 : ℕ) ≤ inner ℝ (hessian f xStar z) z)
    (hess_upper : ∀ z : E, inner ℝ (hessian f xStar z) z ≤ L * ‖z‖ ^ (2 : ℕ))
    (hgradStar : ∇ f xStar = 0)
    (h0 : trajectoryDistance μ L f xStar x0 0 < (2 * μ / (M : ℝ)))
    (hμ : 0 < μ) (hμL : μ ≤ L) :
    HasGeometricRateOfConvergence (radiusGap μ L M f xStar x0) ((2 * μ /
        (L + μ)) / (1 + (2 * μ / (L + μ)))) ((radiusGap μ L M f xStar x0 0)) := by
  have hLμ : 0 < L + μ := by
    nlinarith
  have hone_add_q_pos : 0 < 1 + (2 * μ / (L + μ)) := by
    positivity
  have hq_le_one : (2 * μ / (L + μ)) / (1 + (2 * μ / (L + μ))) ≤ 1 := by
    exact (div_le_iff₀ hone_add_q_pos).2 <| by
      nlinarith
  have hcontract : 1 - (2 * μ / (L + μ)) / (1 + (2 * μ / (L + μ))) = 1 / (1 + (2 * μ / (L + μ))) := by
    field_simp [hone_add_q_pos.ne'] <;> ring
  -- Package the pointwise gap contraction through the generic one-step geometric-rate API.
  refine HasGeometricRateOfConvergence.of_step_bound hq_le_one ?_ ?_
  · exact le_rfl
  · intro k
    calc
      (radiusGap μ L M f xStar x0 (k + 1)) ≤ radiusGap μ L M f xStar x0 k / (1 + (2 * μ / (L + μ))) := by
        exact gradient_traj_gap_step_bound
          (hf := hf) (hess_lower := hess_lower) (hess_upper := hess_upper)
          (hgradStar := hgradStar) h0 hμ hμL k
      _ = (1 - (2 * μ / (L + μ)) / (1 + (2 * μ / (L + μ)))) * radiusGap μ L M f xStar x0 k := by
        rw [hcontract]
        ring

/-- For an objective with globally `M`-Lipschitz Hessian and Hessian quadratic bounds
`μ` and `L` at a stationary point `xStar`, fixed-step gradient descent starting in the open
ball of radius `R = 2 * μ / M` about `xStar` has geometric distance decay. The step is
`2 / (L + μ)`, the geometric factor is `1 - 2 * μ / (L + 3 * μ)`, and the initial
coefficient is `R * ‖x0 - xStar‖ / (R - ‖x0 - xStar‖)`. -/
-- The gradient Taylor remainder compares the gradient with the Hessian linearization
-- at the stationary point. The Hessian bounds and the remainder give the local coefficients
-- μ - (M / 2) rₖ and L + (M / 2) rₖ for the distance rₖ.
-- The strict radius bound and M > 0 give μ > 0. For a nonzero initial displacement
-- the quadratic bounds give μ ≤ L, and the scalar gap recurrence yields geometric decay.
theorem local_linear_rate_of_lipschitz_hessian
    (hf : f ∈ Set.ofPred (HasLipschitzContinuousHessian (M : NNReal)))
    (hess_lower : ∀ z : E, μ * ‖z‖ ^ (2 : ℕ) ≤ inner ℝ (hessian f xStar z) z)
    (hess_upper : ∀ z : E, inner ℝ (hessian f xStar z) z ≤ L * ‖z‖ ^ (2 : ℕ))
    (hgradStar : ∇ f xStar = 0)
    (h0 : ‖x0 - xStar‖ < (2 * μ / (M : ℝ))) :
    HasGeometricRateOfConvergence
      (fun k : ℕ ↦ ‖gradient_method f (fun _ ↦ 2 / (L + μ)) x0 k - xStar‖)
      (2 * μ / (L + 3 * μ))
      ((2 * μ / (M : ℝ)) * ‖x0 - xStar‖ / ((2 * μ / (M : ℝ)) - ‖x0 - xStar‖)) := by
  let step : ℝ := 2 / (L + μ)
  let radius : ℝ := 2 * μ / (M : ℝ)
  let q : ℝ := 2 * μ / (L + μ)
  let rate : ℝ := 2 * μ / (L + 3 * μ)
  let traj := gradient_method f (fun _ ↦ step) x0
  let r := trajectoryDistance μ L f xStar x0
  let gap := radiusGap μ L M f xStar x0
  have hM : 0 < (M : ℝ) := by
    exact_mod_cast (show 0 < (M : NNReal) from by
      exact pos_iff_ne_zero.mpr (Units.ne_zero M))
  by_cases hx0 : x0 = xStar
  · have htraj_fixed : ∀ k : ℕ, traj k = xStar := by
      intro k
      induction k with
      | zero =>
          simpa [traj, gradient_method_zero, hx0]
      | succ k ih =>
          calc
            traj (k + 1) = traj k - step • ∇ f (traj k) := by
              exact gradient_method_succ f (fun _ ↦ step) x0 k
            _ = xStar - step • ∇ f xStar := by
              rw [ih]
            _ = xStar := by
              rw [hgradStar]
              simp
    intro k
    change ‖traj k - xStar‖ ≤
        (radius * ‖x0 - xStar‖ / (radius - ‖x0 - xStar‖)) * (1 - rate) ^ k
    rw [htraj_fixed k]
    simp [hx0]
  · have hμL : μ ≤ L :=
      mu_le_L_of_nonzero_displacement
        (hess_lower := hess_lower) (hess_upper := hess_upper) hx0
    have hradius_pos : 0 < radius := by
      exact lt_of_le_of_lt (norm_nonneg _) h0
    have hμ : 0 < μ := by
      have htwo_mu_pos : 0 < 2 * μ :=
        (div_pos_iff_of_pos_right hM).mp hradius_pos
      nlinarith
    have hstart : trajectoryDistance μ L f xStar x0 0 < radius := by
      simpa only [trajectoryDistance, gradient_method_zero] using h0
    have hradius_lt := gradient_traj_strict_radius_invariant
      (hf := hf) (hess_lower := hess_lower) (hess_upper := hess_upper)
      (hgradStar := hgradStar) hstart hμ hμL
    have hgap_rate :=
      gradient_traj_gap_geometric_rate
        (hf := hf) (hess_lower := hess_lower) (hess_upper := hess_upper)
        (hgradStar := hgradStar) hstart hμ hμL
    have hrate : q / (1 + q) = rate :=
      local_gap_rate_eq_rate (hμ := hμ) (hμL := hμL)
    intro k
    change ‖traj k - xStar‖ ≤
      (radius * ‖x0 - xStar‖ / (radius - ‖x0 - xStar‖)) * (1 - rate) ^ k
    -- Bound the distance by `radius * gap k`, then insert the geometric decay of `gap`.
    calc
      ‖traj k - xStar‖ = r k := rfl
      _ ≤ radius * gap k := by
        have hrk_nonneg : 0 ≤ r k := norm_nonneg _
        have hden_pos : 0 < radius - r k := sub_pos.mpr (hradius_lt k)
        have hbound : r k ≤ (radius * r k) / (radius - r k) := by
          exact (le_div_iff₀ hden_pos).2 <| by
            nlinarith [hrk_nonneg]
        have hradius_gap :
            radius * gap k = (radius * r k) / (radius - r k) := by
          change radius * (r k / (radius - r k)) = (radius * r k) / (radius - r k)
          simpa [div_eq_mul_inv, mul_assoc]
        rw [hradius_gap]
        exact hbound
      _ ≤ radius * (gap 0 * (1 - q / (1 + q)) ^ k) := by
        gcongr
        exact hgap_rate k
      _ = (radius * gap 0) * (1 - rate) ^ k := by
        rw [hrate]
        ring
      _ = (radius * ‖x0 - xStar‖ / (radius - ‖x0 - xStar‖)) * (1 - rate) ^ k := by
        have hgap0 :
            radius * gap 0 = radius * ‖x0 - xStar‖ / (radius - ‖x0 - xStar‖) := by
          change radius * (r 0 / (radius - r 0)) =
              radius * ‖x0 - xStar‖ / (radius - ‖x0 - xStar‖)
          simp [r, trajectoryDistance, gradient_method_zero, div_eq_mul_inv, mul_assoc]
        rw [hgap0]

end GradientDescent

end

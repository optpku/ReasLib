/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Order.WeightedPotential
import ReasLib.Analysis.Calculus.Gradient.Optimality
import ReasLib.Analysis.Calculus.LSmooth.Cocoercive
import ReasLib.Analysis.Convex.FirstOrder.Gradient
public import ReasLib.Analysis.Convex.SeminormSmooth
public import ReasLib.Analysis.Calculus.LSmooth.UpperBound
public import ReasLib.Analysis.Convex.FirstOrder
public import ReasLib.Optimization.Algorithms.GradientDescent.Descent
public import ReasLib.Optimization.Algorithms.GradientDescent.Iteration
import all ReasLib.Optimization.Algorithms.GradientDescent.Descent

/-!
# Objective-value rates for fixed-step gradient descent

For a convex smooth objective and a constant step `a > 0` with
`La ≤ 1`, telescoping squared distances gives an inverse-iteration
objective-gap bound against any comparison point. At a minimizer this
gives an explicit iteration budget for a prescribed accuracy.

The module also gives a rational gap bound in terms of the initial
gap and distance to a minimizer for `0 ≤ h ≤ 2 / L`. For the step
`1 / L`, it includes the bound `2 L ‖x₀ - x⋆‖² / (k + 4)`.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course* (2004), Chapter 2.
-/

@[expose] public section
noncomputable section
section
open Set InnerProductSpace
open scoped BigOperators
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f : E → ℝ} {L : NNReal}

/-- For a convex L-smooth objective, a trajectory with positive constant step a and L a ≤ 1 bounds the objective gap to any comparison point by its initial squared distance divided by twice the elapsed stepsize. -/
theorem is_l_smooth_on.gradient_descent_rate (hf : is_l_smooth_on f univ L)
    (hc : ConvexOn ℝ univ f) {x : ℕ → E} {a : ℝ} (ha : 0 < a)
    (hstep : (L : ℝ) * a ≤ 1)
    (hupdate : ∀ k : ℕ, x (k + 1) = x k - a • gradient f (x k)) (k : ℕ) (z : E) :
    f (x (k + 1)) - f z ≤ 1 / (2 * ((k : ℝ) + 1) * a) * ‖x 0 - z‖ ^ 2 := by
  let u := fun i : ℕ ↦ f (x (i + 1)) - f z
  let V := fun i : ℕ ↦ ‖x i - z‖ ^ 2
  have hmono : Antitone (fun i ↦ f (x i)) := antitone_nat_of_succ_le (fun i ↦ by
    rw [hupdate i]
    have hd := gradient_step_le_half hf ha.le hstep (x i)
    nlinarith [mul_nonneg (show 0 ≤ a / 2 by positivity) (sq_nonneg ‖gradient f (x i)‖)])
  have hu : Antitone u := by
    intro i j hij
    exact sub_le_sub_right (hmono (Nat.add_le_add_right hij 1)) (f z)
  have hp (i : ℕ) : 2 * a * u i ≤ V i - V (i + 1) := by
    dsimp [u, V]
    rw [hupdate i]
    exact hf.gradient_step_potential hc ha.le hstep (x i) z
  have h := hu.le_div_mul_succ_of_mul_le_sub (show 0 < 2 * a by positivity) k
    (fun i _ => hp i) (sq_nonneg ‖x (k + 1) - z‖)
  have hden : 2 * a * ((k : ℝ) + 1) = 2 * ((k : ℝ) + 1) * a := by ring
  rw [hden] at h
  simpa only [u, V, div_eq_mul_inv, one_div, one_mul, mul_comm] using h

end

section
open Set Filter Topology InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ} {L : NNReal}
variable [FiniteDimensional ℝ E]

/-- After k ≥ 1 steps of size a > 0 with L a ≤ 1, the objective gap to z is at most ‖x0-z‖²/(2ak). -/
theorem is_l_smooth_on.gradient_method_rate
    (hf : is_l_smooth_on f univ L) (hc : ConvexOn ℝ univ f)
    {a : ℝ} (ha : 0 < a) (hstep : (L : ℝ)*a ≤ 1)
    (x0 z : E) {k : ℕ} (hk : 1 ≤ k) :
    f (gradient_method f (fun _ => a) x0 k)-f z ≤ ‖x0-z‖^2/(2*a*(k : ℝ)) := by
  cases k with
  | zero => omega
  | succ n =>
    have hr := hf.gradient_descent_rate hc ha hstep
      (gradient_method_succ f (fun _ => a) x0) n z
    rw [gradient_method_zero] at hr
    exact hr.trans_eq (by
      simp only [Nat.cast_succ, div_eq_mul_inv, mul_inv_rev, one_mul]
      ring)

/- The standard GD step `1/L` gives the explicit coefficient `L/(2k)`. -/

end

section
open Set Filter Topology InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ} {L : NNReal}
variable [FiniteDimensional ℝ E]

/-- With positive smoothness constant L and stepsize 1/L, the objective gap to z after k ≥ 1 steps is at most L‖x0-z‖²/(2k). -/
theorem is_l_smooth_on.gradient_method_inverse_smoothness_rate
    (hf : is_l_smooth_on f univ L) (hc : ConvexOn ℝ univ f) (hL : 0 < L)
    (x0 z : E) {k : ℕ} (hk : 1 ≤ k) :
    f (gradient_method f (fun _ => 1/(L : ℝ)) x0 k)-f z ≤
      (L : ℝ)*‖x0-z‖^2/(2*(k : ℝ)) := by
  have hLr : (0 : ℝ) < L := hL
  have hr := hf.gradient_method_rate hc (one_div_pos.mpr hLr)
    (by simp [div_eq_mul_inv, ne_of_gt hLr]) x0 z hk
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  exact hr.trans_eq (by field_simp [ne_of_gt hLr, hk0])

/- A concrete iteration budget guarantees the requested objective accuracy for
the recursive GD method. For positive epsilon, the budget is equivalently
`k ≥ ‖x0-z‖²/(2*a*epsilon)`; the theorem also includes the nonnegative gap. -/

end

section
open Set Filter Topology InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ} {L : NNReal}
variable [FiniteDimensional ℝ E]

/-- For a minimizing point z and positive step a with L a ≤ 1, the budget ‖x0-z‖² ≤ 2akε guarantees an objective gap in [0, ε] after k ≥ 1 steps. -/
theorem is_l_smooth_on.gradient_method_gap_le_of_iteration_budget
    (hf : is_l_smooth_on f univ L) (hc : ConvexOn ℝ univ f)
    {a : ℝ} (ha : 0 < a) (hstep : (L : ℝ)*a ≤ 1) (x0 : E)
    {z : E} (hz : IsMinOn f univ z) {k : ℕ} (hk : 1 ≤ k) {ε : ℝ}
    (hbudget : ‖x0-z‖^2 ≤ 2*a*(k : ℝ)*ε) :
    0 ≤ f (gradient_method f (fun _ => a) x0 k)-f z ∧
      f (gradient_method f (fun _ => a) x0 k)-f z ≤ ε := by
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  refine ⟨sub_nonneg.mpr (hz (mem_univ _)), ?_⟩
  apply (hf.gradient_method_rate hc ha hstep x0 z hk).trans
  apply (div_le_iff₀ (show 0 < 2*a*(k : ℝ) by positivity)).mpr
  simpa only [mul_comm] using hbudget

/- The recursive strongly convex GD method has explicit geometric distance and
objective bounds, including a verified contraction factor. -/

end

section

open scoped Gradient SmoothConvex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : NNReal} {f : E → ℝ}

section

variable [CompleteSpace E]

/-- For a whole-space convex C¹ objective with L-Lipschitz gradient and global minimizer
`xStar`, constant-step gradient descent with 0 ≤ h ≤ 2 / L bounds every objective gap
in terms of the initial gap and squared distance to the minimizer. -/
theorem gradientMethod_objective_gap_le_explicit_rate
    (hconv : ConvexOn ℝ Set.univ f)
    (hf_C1 : ContDiff ℝ 1 f)
    (hgrad : LipschitzWith L (∇ f))
    (xStar : E) (hxStar : IsMinOn f Set.univ xStar)
    (h : ℝ) (hh_nonneg : 0 ≤ h) (hh_le : h ≤ 2 / (L : ℝ))
    (x0 : E) (k : ℕ) :
    f (gradient_method f (fun _ ↦ h) x0 k) - f xStar ≤
      (2 * (f x0 - f xStar) * ‖x0 - xStar‖ ^ (2 : ℕ)) /
        (2 * ‖x0 - xStar‖ ^ (2 : ℕ) +
          h * (2 - (L : ℝ) * h) * (k : ℝ) * (f x0 - f xStar)) := by
  let traj : ℕ → E := gradient_method f (fun _ ↦ h) x0
  let Δ : ℕ → ℝ := fun i ↦ f (traj i) - f xStar
  let R2 : ℝ := ‖x0 - xStar‖ ^ (2 : ℕ)
  let ω : ℝ := h * (2 - (L : ℝ) * h) / 2
  have hgradAt : ∀ x : E, HasGradientAt f (∇ f x) x :=
    fun x ↦ (hf_C1.differentiable_one x).hasGradientAt
  have hxStar_min : ∀ y : E, f xStar ≤ f y := by
    intro y
    exact (isMinOn_iff.mp hxStar) y (by simp)
  have hΔ_nonneg : ∀ i : ℕ, 0 ≤ Δ i := by
    intro i
    dsimp [Δ, traj]
    exact sub_nonneg.mpr (hxStar_min (traj i))
  have hω_nonneg : 0 ≤ ω := by
    -- The textbook correction factor is nonnegative on the full monotonicity interval.
    by_cases hL0 : (L : ℝ) = 0
    · have hh_nonpos : h ≤ 0 := by
        simpa [hL0] using hh_le
      have hh_zero : h = 0 := by
        linarith
      simp [ω, hh_zero, hL0]
    · have hL_pos : 0 < (L : ℝ) :=
        lt_of_le_of_ne (by exact_mod_cast L.2) (by simpa [eq_comm] using hL0)
      have hmul : (L : ℝ) * h ≤ 2 := by
        simpa [mul_comm] using (le_div_iff₀ hL_pos).mp hh_le
      dsimp [ω]
      nlinarith
  have hmono_f :
      Antitone (fun i ↦ f (traj i)) := by
    refine antitone_nat_of_succ_le ?_
    intro i
    have hstep :=
      gradient_step_value_decrease_of_contDiffOne_withLipschitzGradient
        (hf := hf_C1) (hgrad := hgrad) (traj i) h
    have hcoeff_nonneg : 0 ≤ h * (1 - ((L : ℝ) * h) / 2) := by
      dsimp [ω] at hω_nonneg
      nlinarith
    have hdrop_nonneg :
        0 ≤ h * (1 - ((L : ℝ) * h) / 2) * ‖∇ f (traj i)‖ ^ (2 : ℕ) := by
      positivity
    simpa [traj, gradient_method_succ] using hstep.trans (sub_le_self _ hdrop_nonneg)
  have hmono : Antitone Δ := by
    intro i j hij
    dsimp [Δ]
    exact sub_le_sub_right (hmono_f hij) _
  have hsqdist_step :
      ∀ x : E, ‖(x - h • ∇ f x) - xStar‖ ^ (2 : ℕ) ≤ ‖x - xStar‖ ^ (2 : ℕ) := by
    intro x
    -- Expand one step and use the minimizer-pairing inequality.
    have hpair :=
      hconv.inv_mul_gradient_norm_sq_le_inner_of_isMinOn hgradAt hgrad hxStar x
    have hcoeff_nonpos : h ^ (2 : ℕ) - 2 * h / (L : ℝ) ≤ 0 := by
      by_cases hL0 : (L : ℝ) = 0
      · have hh_nonpos : h ≤ 0 := by
          simpa [hL0] using hh_le
        have hh_zero : h = 0 := by
          linarith
        simp [hh_zero, hL0]
      · have hL_pos : 0 < (L : ℝ) :=
          lt_of_le_of_ne (by exact_mod_cast L.2) (by simpa [eq_comm] using hL0)
        have hsq_le : h ^ (2 : ℕ) ≤ 2 * h / (L : ℝ) := by
          have hh' : h * h ≤ h * (2 / (L : ℝ)) :=
            mul_le_mul_of_nonneg_left hh_le hh_nonneg
          calc
            h ^ (2 : ℕ) = h * h := by ring
            _ ≤ h * (2 / (L : ℝ)) := hh'
            _ = 2 * h / (L : ℝ) := by ring
        linarith
    have hpair' :
        (-2 * h) * inner ℝ (∇ f x) (x - xStar) ≤
          (-2 * h) * ((1 / (L : ℝ)) * ‖∇ f x‖ ^ (2 : ℕ)) := by
      exact mul_le_mul_of_nonpos_left hpair (by nlinarith)
    have hexpand :
        ‖(x - h • ∇ f x) - xStar‖ ^ (2 : ℕ) =
          ‖x - xStar‖ ^ (2 : ℕ) - 2 * h * inner ℝ (∇ f x) (x - xStar) +
            h ^ (2 : ℕ) * ‖∇ f x‖ ^ (2 : ℕ) := by
      calc
        ‖(x - h • ∇ f x) - xStar‖ ^ (2 : ℕ) =
            ‖(x - xStar) - h • ∇ f x‖ ^ (2 : ℕ) := by
              abel_nf
        _ = ‖x - xStar‖ ^ (2 : ℕ) - 2 * inner ℝ (x - xStar) (h • ∇ f x) +
              ‖h • ∇ f x‖ ^ (2 : ℕ) := by
              simpa using norm_sub_sq_real (x - xStar) (h • ∇ f x)
        _ = ‖x - xStar‖ ^ (2 : ℕ) - 2 * h * inner ℝ (∇ f x) (x - xStar) +
              h ^ (2 : ℕ) * ‖∇ f x‖ ^ (2 : ℕ) := by
              rw [real_inner_smul_right, real_inner_comm]
              simp [norm_smul, Real.norm_of_nonneg hh_nonneg, sq]
              ring
    have hrest_nonpos :
        (-2 * h) * ((1 / (L : ℝ)) * ‖∇ f x‖ ^ (2 : ℕ)) +
            h ^ (2 : ℕ) * ‖∇ f x‖ ^ (2 : ℕ) ≤
          0 := by
      have hnorm_nonneg : 0 ≤ ‖∇ f x‖ ^ (2 : ℕ) := by
        positivity
      have hrewrite :
          (-2 * h) * ((1 / (L : ℝ)) * ‖∇ f x‖ ^ (2 : ℕ)) +
              h ^ (2 : ℕ) * ‖∇ f x‖ ^ (2 : ℕ) =
            (h ^ (2 : ℕ) - 2 * h / (L : ℝ)) * ‖∇ f x‖ ^ (2 : ℕ) := by
        ring
      rw [hrewrite]
      exact mul_nonpos_of_nonpos_of_nonneg hcoeff_nonpos hnorm_nonneg
    calc
      ‖(x - h • ∇ f x) - xStar‖ ^ (2 : ℕ) =
          ‖x - xStar‖ ^ (2 : ℕ) - 2 * h * inner ℝ (∇ f x) (x - xStar) +
            h ^ (2 : ℕ) * ‖∇ f x‖ ^ (2 : ℕ) := hexpand
      _ ≤ ‖x - xStar‖ ^ (2 : ℕ) +
            ((-2 * h) * ((1 / (L : ℝ)) * ‖∇ f x‖ ^ (2 : ℕ)) +
              h ^ (2 : ℕ) * ‖∇ f x‖ ^ (2 : ℕ)) := by
            linarith
      _ ≤ ‖x - xStar‖ ^ (2 : ℕ) := by
            linarith
  have hsqdist_le_initial : ∀ i : ℕ, ‖traj i - xStar‖ ^ (2 : ℕ) ≤ R2 := by
    intro i
    induction i with
    | zero =>
        simp [traj, R2, gradient_method_zero]
    | succ i hi =>
        -- Iterating the one-step estimate bounds every radius by its initial value.
        have hstep := hsqdist_step (traj i)
        simpa [traj, R2, gradient_method_succ] using le_trans hstep hi
  have hgap_sq_le : ∀ i : ℕ, (Δ i) ^ (2 : ℕ) ≤ R2 * ‖∇ f (traj i)‖ ^ (2 : ℕ) := by
    intro i
    -- Combine the convex lower-tangent inequality with Cauchy-Schwarz and the radius invariant.
    have htangent :=
      hconv.lower_tangent_plane_of_hasGradientWithinAt
        (traj i) (by simp) (∇ f (traj i))
        ((hasGradientWithinAt_univ).2 (hgradAt (traj i)))
        xStar (by simp)
    have hfirst :
        Δ i ≤ inner ℝ (∇ f (traj i)) (traj i - xStar) := by
      have hsub :
          inner ℝ (∇ f (traj i)) (xStar - traj i) =
            -inner ℝ (∇ f (traj i)) (traj i - xStar) := by
        have : xStar - traj i = -(traj i - xStar) := by
          abel_nf
        rw [this, inner_neg_right]
      dsimp only [Δ]
      rw [hsub] at htangent
      linarith
    have hcs :
        Δ i ≤ ‖∇ f (traj i)‖ * ‖traj i - xStar‖ := by
      exact le_trans (le_trans hfirst (le_abs_self _)) (abs_real_inner_le_norm _ _)
    have hrad :
        ‖traj i - xStar‖ ≤ ‖x0 - xStar‖ := by
      exact
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <|
          by simpa [R2, pow_two] using hsqdist_le_initial i
    have hcs' :
        Δ i ≤ ‖∇ f (traj i)‖ * ‖x0 - xStar‖ := by
      exact le_trans hcs (mul_le_mul_of_nonneg_left hrad (norm_nonneg _))
    have hsq :=
      (sq_le_sq₀ (hΔ_nonneg i)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2 hcs'
    simpa [R2, pow_two, mul_assoc, mul_left_comm, mul_comm] using hsq
  by_cases hΔ0_zero : Δ 0 = 0
  · -- If the initial gap vanishes, monotonicity and nonnegativity force every later gap to vanish.
    have hgap0 : f x0 - f xStar = 0 := by
      simpa [Δ, traj, gradient_method_zero] using hΔ0_zero
    have hΔk_zero : Δ k = 0 := by
      have hk_le_zero : Δ k ≤ 0 := by
        simpa only [hΔ0_zero] using hmono (Nat.zero_le k)
      exact le_antisymm hk_le_zero (hΔ_nonneg k)
    change Δ k ≤ _
    simp [hΔk_zero, hgap0]
  · have hΔ0_pos : 0 < Δ 0 :=
        lt_of_le_of_ne (hΔ_nonneg 0) (Ne.symm hΔ0_zero)
    have hR2_nonneg : 0 ≤ R2 := by
      dsimp [R2]
      positivity
    have hR2_pos : 0 < R2 := by
      have hR2_ne : R2 ≠ 0 := by
        intro hR2_zero
        have hnorm_zero : ‖x0 - xStar‖ = 0 := by
          have hsq_zero : ‖x0 - xStar‖ ^ (2 : ℕ) = 0 := by
            simpa [R2] using hR2_zero
          nlinarith [norm_nonneg (x0 - xStar)]
        have hx0_eq : x0 = xStar := by
          exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)
        have : Δ 0 = 0 := by
          simp [Δ, traj, gradient_method_zero, hx0_eq]
        exact hΔ0_zero this
      exact lt_of_le_of_ne hR2_nonneg hR2_ne.symm
    have hstep_rec :
        ∀ i : ℕ, Δ (i + 1) ≤ Δ i - (ω / R2) * (Δ i) ^ (2 : ℕ) := by
      intro i
      -- Eliminate the gradient norm using the squared gap estimate.
      have hdrop :=
        gradient_step_value_decrease_of_contDiffOne_withLipschitzGradient
          (hf := hf_C1) (hgrad := hgrad) (traj i) h
      have hdrop_step :
          f (traj (i + 1)) ≤
            f (traj i) - h * (1 - ((L : ℝ) * h) / 2) * ‖∇ f (traj i)‖ ^ (2 : ℕ) := by
        simpa [traj, gradient_method_succ] using hdrop
      have hdrop' :
          Δ (i + 1) ≤ Δ i - ω * ‖∇ f (traj i)‖ ^ (2 : ℕ) := by
        have hω_eq : h * (1 - ((L : ℝ) * h) / 2) = ω := by
          dsimp [ω]
          ring
        have hdrop_gap :
            f (traj (i + 1)) - f xStar ≤
              (f (traj i) - f xStar) -
                h * (1 - ((L : ℝ) * h) / 2) * ‖∇ f (traj i)‖ ^ (2 : ℕ) := by
          linarith
        simpa [Δ, hω_eq] using hdrop_gap
      have hgrad_elim :
          (ω / R2) * (Δ i) ^ (2 : ℕ) ≤ ω * ‖∇ f (traj i)‖ ^ (2 : ℕ) := by
        have hdiv :
            (Δ i) ^ (2 : ℕ) / R2 ≤ ‖∇ f (traj i)‖ ^ (2 : ℕ) := by
          exact (div_le_iff₀ hR2_pos).2 <|
            by simpa [mul_assoc, mul_left_comm, mul_comm] using hgap_sq_le i
        have hmul := mul_le_mul_of_nonneg_left hdiv hω_nonneg
        simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hmul
      linarith
    by_cases hΔk_zero : Δ k = 0
    · have hcoeff_nonneg : 0 ≤ h * (2 - (L : ℝ) * h) := by
        dsimp [ω] at hω_nonneg
        nlinarith
      have hrhs_nonneg :
          0 ≤
            (2 * (f x0 - f xStar) * ‖x0 - xStar‖ ^ (2 : ℕ)) /
              (2 * ‖x0 - xStar‖ ^ (2 : ℕ) +
                h * (2 - (L : ℝ) * h) * (k : ℝ) * (f x0 - f xStar)) := by
        have hgap0_nonneg : 0 ≤ f x0 - f xStar := by
          simpa [Δ, traj, gradient_method_zero] using hΔ_nonneg 0
        have hden_nonneg :
            0 ≤ 2 * ‖x0 - xStar‖ ^ (2 : ℕ) +
              h * (2 - (L : ℝ) * h) * (k : ℝ) * (f x0 - f xStar) := by
          positivity
        exact div_nonneg (by positivity) hden_nonneg
      change Δ k ≤ _
      rwa [hΔk_zero]
    · have hΔk_pos : 0 < Δ k :=
          lt_of_le_of_ne (hΔ_nonneg k) (Ne.symm hΔk_zero)
      have hΔ_pos_prefix : ∀ {i : ℕ}, i ≤ k → 0 < Δ i := by
        intro i hik
        exact lt_of_lt_of_le hΔk_pos (hmono hik)
      have hrecip_step :
          ∀ i : ℕ, i < k → ω / R2 ≤ 1 / Δ (i + 1) - 1 / Δ i := by
        intro i hik
        have hi1_le : i + 1 ≤ k := Nat.succ_le_of_lt hik
        have hi_le : i ≤ k := Nat.le_trans (Nat.le_succ i) hi1_le
        have hΔi_pos : 0 < Δ i := hΔ_pos_prefix hi_le
        have hΔi1_pos : 0 < Δ (i + 1) := hΔ_pos_prefix hi1_le
        have hmono_step : Δ (i + 1) ≤ Δ i := hmono (Nat.le_succ i)
        have hdiff :
            (ω / R2) * (Δ i) ^ (2 : ℕ) ≤ Δ i - Δ (i + 1) := by
          linarith [hstep_rec i]
        have hmul_sq :
            ω * (Δ i) ^ (2 : ℕ) ≤ R2 * (Δ i - Δ (i + 1)) := by
          have hmul := mul_le_mul_of_nonneg_left hdiff hR2_nonneg
          simpa [div_eq_mul_inv, hR2_pos.ne', mul_assoc, mul_left_comm, mul_comm] using hmul
        have hmul_prod :
            ω * (Δ i * Δ (i + 1)) ≤ R2 * (Δ i - Δ (i + 1)) := by
          have hleft :
              ω * (Δ i * Δ (i + 1)) ≤ ω * ((Δ i) * Δ i) := by
            gcongr
          calc
            ω * (Δ i * Δ (i + 1)) ≤ ω * (Δ i * Δ i) := hleft
            _ = ω * (Δ i) ^ (2 : ℕ) := by ring
            _ ≤ R2 * (Δ i - Δ (i + 1)) := hmul_sq
        have htmp :
            ω ≤ R2 * ((Δ i - Δ (i + 1)) / (Δ i * Δ (i + 1))) := by
          have hprod_pos : 0 < Δ i * Δ (i + 1) := mul_pos hΔi_pos hΔi1_pos
          have htmp' :
              ω ≤ (R2 * (Δ i - Δ (i + 1))) / (Δ i * Δ (i + 1)) := by
            exact (le_div_iff₀ hprod_pos).2 <|
              by simpa [mul_assoc, mul_left_comm, mul_comm] using hmul_prod
          simpa [mul_div_assoc, mul_assoc, mul_left_comm, mul_comm] using htmp'
        have hfrac :
            ω / R2 ≤ (Δ i - Δ (i + 1)) / (Δ i * Δ (i + 1)) := by
          exact (div_le_iff₀ hR2_pos).2 <|
            by simpa [mul_assoc, mul_left_comm, mul_comm] using htmp
        have hrewrite :
            (Δ i - Δ (i + 1)) / (Δ i * Δ (i + 1)) =
              1 / Δ (i + 1) - 1 / Δ i := by
          field_simp [hΔi_pos.ne', hΔi1_pos.ne']
        simpa [hrewrite] using hfrac
      have hrecip_lower :
          ∀ n : ℕ, n ≤ k → 1 / Δ n ≥ 1 / Δ 0 + (n : ℝ) * (ω / R2) := by
        intro n
        induction n with
        | zero =>
            intro _
            simp
        | succ n ihn =>
            intro hnk
            have hn_le : n ≤ k := Nat.le_trans (Nat.le_succ n) hnk
            have hn_lt : n < k := lt_of_lt_of_le (Nat.lt_succ_self n) hnk
            have hprev := ihn hn_le
            have hstep := hrecip_step n hn_lt
            have hsucc_cast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by
              norm_num
            rw [hsucc_cast]
            nlinarith
      have hk_lower :
          1 / Δ 0 + (k : ℝ) * (ω / R2) ≤ 1 / Δ k := by
        linarith [hrecip_lower k le_rfl]
      have hsum_pos :
          0 < 1 / Δ 0 + (k : ℝ) * (ω / R2) := by
        have hbase_pos : 0 < 1 / Δ 0 := one_div_pos.mpr hΔ0_pos
        have htail_nonneg : 0 ≤ (k : ℝ) * (ω / R2) := by
          positivity
        linarith
      have hk_inv :
          Δ k ≤ 1 / (1 / Δ 0 + (k : ℝ) * (ω / R2)) := by
        simpa [one_div, hΔk_pos.ne', hsum_pos.ne'] using
          (one_div_le_one_div_of_le hsum_pos hk_lower)
      have hden_pos :
          0 < 2 * R2 + h * (2 - (L : ℝ) * h) * (k : ℝ) * (Δ 0) := by
        have hcoeff_nonneg : 0 ≤ h * (2 - (L : ℝ) * h) := by
          dsimp [ω] at hω_nonneg
          nlinarith
        positivity
      have hmid_rewrite :
          1 / (1 / Δ 0 + (k : ℝ) * (ω / R2)) =
            (Δ 0 * R2) / (R2 + ω * (k : ℝ) * Δ 0) := by
        have hmid_den_pos : 0 < R2 + ω * (k : ℝ) * Δ 0 := by
          positivity
        field_simp [hΔ0_pos.ne', hR2_pos.ne', hsum_pos.ne', hmid_den_pos.ne']
      have hfinal_rewrite :
          (Δ 0 * R2) / (R2 + ω * (k : ℝ) * Δ 0) =
            (2 * Δ 0 * R2) /
              (2 * R2 + h * (2 - (L : ℝ) * h) * (k : ℝ) * Δ 0) := by
        have hden_eq :
            R2 + ω * (k : ℝ) * Δ 0 =
              (2 * R2 + h * (2 - (L : ℝ) * h) * (k : ℝ) * Δ 0) / 2 := by
          dsimp [ω]
          ring
        rw [hden_eq]
        field_simp [hden_pos.ne']
      have hk_final :
          Δ k ≤
            (2 * Δ 0 * R2) /
              (2 * R2 + h * (2 - (L : ℝ) * h) * (k : ℝ) * Δ 0) := by
        calc
          Δ k ≤ 1 / (1 / Δ 0 + (k : ℝ) * (ω / R2)) := hk_inv
          _ = (Δ 0 * R2) / (R2 + ω * (k : ℝ) * Δ 0) := hmid_rewrite
          _ = (2 * Δ 0 * R2) /
                (2 * R2 + h * (2 - (L : ℝ) * h) * (k : ℝ) * Δ 0) := hfinal_rewrite
      simpa [Δ, traj, R2, gradient_method_zero, mul_assoc, mul_left_comm, mul_comm] using hk_final

/-- For a smooth convex objective with `L > 0` and global minimizer `xStar`, gradient descent
with step `1 / L` has objective gap at iterate `k` at most `2 L ‖x0 - xStar‖² / (k + 4)`. -/
theorem GradientDescent.inv_step_gap_le
    (hconv : ConvexOn ℝ Set.univ f)
    (hgrad : ∀ x : E, HasGradientAt f (∇ f x) x)
    (hgrad_lipschitz : LipschitzWith L (∇ f))
    (xStar : E) (hxStar : IsMinOn f Set.univ xStar) (x0 : E)
    (hL : 0 < (L : ℝ)) (k : ℕ) :
    f (gradient_method f (fun _ ↦ 1 / (L : ℝ)) x0 k) - f xStar ≤
      (2 * (L : ℝ) * ‖x0 - xStar‖ ^ (2 : ℕ)) / (k + 4 : ℝ) := by
  by_cases hx0 : x0 = xStar
  · subst x0
    have hgrad0 : ∇ f xStar = 0 := hxStar.gradient_eq_zero
    have htraj : ∀ n : ℕ, gradient_method f (fun _ ↦ 1 / (L : ℝ)) xStar n = xStar := by
      intro n
      induction n with
      | zero =>
          exact gradient_method_zero f (fun _ ↦ 1 / (L : ℝ)) xStar
      | succ n hn =>
          -- A trajectory started at a minimizer stays fixed because the gradient vanishes there.
          rw [gradient_method_succ, hn, hgrad0]
          simp
    rw [htraj k]
    simp
  · let traj : ℕ → E := gradient_method f (fun _ ↦ 1 / (L : ℝ)) x0
    let Δ0 : ℝ := f x0 - f xStar
    let R2 : ℝ := ‖x0 - xStar‖ ^ (2 : ℕ)
    let A : ℝ := ((L : ℝ) / 2) * R2
    let c : ℝ := (k : ℝ) / (L : ℝ)
    have hΔ0_nonneg : 0 ≤ Δ0 := by
      dsimp [Δ0]
      exact sub_nonneg.mpr ((isMinOn_univ_iff.mp hxStar) x0)
    have hR2_pos : 0 < R2 := by
      have hsub_ne : x0 - xStar ≠ 0 := sub_ne_zero.mpr hx0
      have hnorm_pos : 0 < ‖x0 - xStar‖ := norm_pos_iff.mpr hsub_ne
      dsimp [R2]
      positivity
    have hgap0_le : Δ0 ≤ A := by
      simpa [Δ0, R2, A, mul_assoc, mul_left_comm, mul_comm] using
        ReasLib.Analysis.Calculus.gap_le_half_mul_sqdist_of_isMinOn
          hgrad hgrad_lipschitz xStar hxStar x0
    have hraw :=
      gradientMethod_objective_gap_le_explicit_rate hconv
        (ReasLib.Analysis.Calculus.contDiff_one_of_hasGradientAt_lipschitz hgrad hgrad_lipschitz)
        hgrad_lipschitz xStar hxStar
        (1 / (L : ℝ)) (by positivity)
        (by
          have htwo : (1 : ℝ) ≤ 2 := by norm_num
          exact div_le_div_of_nonneg_right htwo hL.le)
        x0 k
    have hraw' :
        f (traj k) - f xStar ≤
          (2 * Δ0 * R2) / (2 * R2 + c * Δ0) := by
      have hone : 2 - (L : ℝ) * (1 / (L : ℝ)) = 1 := by
        field_simp [hL.ne']
        ring
      have hraw0 := hraw
      rw [hone, mul_one] at hraw0
      simpa [traj, Δ0, R2, c, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm,
        add_assoc, add_left_comm, add_comm] using hraw0
    have hmono :
        (2 * Δ0 * R2) / (2 * R2 + c * Δ0) ≤
          (2 * A * R2) / (2 * R2 + c * A) := by
      have hden0_pos : 0 < 2 * R2 + c * Δ0 := by
        positivity
      have hdenA_pos : 0 < 2 * R2 + c * A := by
        positivity
      refine (div_le_div_iff₀ hden0_pos hdenA_pos).2 ?_
      have hscaled := mul_le_mul_of_nonneg_left hgap0_le
        (show 0 ≤ 4 * R2 ^ 2 by positivity)
      calc
        (2 * Δ0 * R2) * (2 * R2 + c * A) =
            (4 * R2 ^ 2) * Δ0 + 2 * Δ0 * R2 * c * A := by ring
        _ ≤ (4 * R2 ^ 2) * A + 2 * Δ0 * R2 * c * A :=
          add_le_add_left hscaled _
        _ = (2 * A * R2) * (2 * R2 + c * Δ0) := by ring
    have hA_eval :
        (2 * A * R2) / (2 * R2 + c * A) =
          (2 * (L : ℝ) * R2) / (k + 4 : ℝ) := by
      -- Evaluate the rational expression after inserting the initial-gap upper bound.
      have hden : 2 * R2 + c * A = (k + 4 : ℝ) * R2 / 2 := by
        dsimp [A, c]
        field_simp [hL.ne']
        ring
      rw [hden]
      have hk4 : (0 : ℝ) < (k : ℝ) + 4 := by positivity
      dsimp [A]
      field_simp [hk4.ne', hR2_pos.ne']
    calc
      f (traj k) - f xStar ≤ (2 * Δ0 * R2) / (2 * R2 + c * Δ0) := hraw'
      _ ≤ (2 * A * R2) / (2 * R2 + c * A) := hmono
      _ = (2 * (L : ℝ) * R2) / (k + 4 : ℝ) := hA_eval
      _ = (2 * (L : ℝ) * ‖x0 - xStar‖ ^ (2 : ℕ)) / (k + 4 : ℝ) := by
            simp [R2]

end

namespace ConvexC1SeminormSmooth

variable [FiniteDimensional ℝ E]

/-- For a finite-dimensional smooth convex objective in the norm seminorm class,
the explicit objective-gap bound holds for every constant step 0 ≤ h ≤ 2 / L. -/
theorem gradientMethod_objective_gap_le_explicit_rate_of_mem_F11
    (hf : f ∈ Set.ofPred (ConvexC1SeminormSmooth (normSeminorm ℝ E) L))
    (xStar : E) (hxStar : IsMinOn f Set.univ xStar)
    (h : ℝ) (hh_nonneg : 0 ≤ h) (hh_le : h ≤ 2 / (L : ℝ))
    (x0 : E) (k : ℕ) :
    f (gradient_method f (fun _ ↦ h) x0 k) - f xStar ≤
      (2 * (f x0 - f xStar) * ‖x0 - xStar‖ ^ (2 : ℕ)) /
        (2 * ‖x0 - xStar‖ ^ (2 : ℕ) +
          h * (2 - (L : ℝ) * h) * (k : ℝ) * (f x0 - f xStar)) :=
  gradientMethod_objective_gap_le_explicit_rate
    hf.convexOn hf.contDiff hf.gradient_lipschitz
    xStar hxStar h hh_nonneg hh_le x0 k

/-- For a smooth convex objective with `L > 0` and global minimizer `xStar`, gradient descent
with step `1 / L` has objective gap at iterate `k` at most `2 L ‖x0 - xStar‖² / (k + 4)`. -/
theorem gradient_method_inv_step_gap_le
    (hf : f ∈ Set.ofPred (ConvexC1SeminormSmooth (normSeminorm ℝ E) L)) (xStar x0 : E)
    (hxStar : IsMinOn f Set.univ xStar)
    (hL : 0 < (L : ℝ)) (k : ℕ) :
    f (gradient_method f (fun _ ↦ 1 / (L : ℝ)) x0 k) - f xStar ≤
      (2 * (L : ℝ) * ‖x0 - xStar‖ ^ (2 : ℕ)) / (k + 4 : ℝ) :=
  GradientDescent.inv_step_gap_le hf.convexOn hf.hasGradientAt hf.gradient_lipschitz
    xStar hxStar x0 hL k

end ConvexC1SeminormSmooth

end

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.GradientDescent.Rate
public import ReasLib.Optimization.BestValue.GradientNorm
import ReasLib.Optimization.Algorithms.GradientDescent.SufficientDecrease
import ReasLib.Analysis.Calculus.Gradient.Optimality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Best gradient norm for reciprocal-step gradient descent

For a smooth convex objective with a global minimizer, the step size
`1 / L` gives a bound on the smallest gradient norm in a finite window.
The window estimate combines objective decrease with the value gap at
its starting iterate. Choosing the start near the midpoint gives a
best gradient norm of order `1 / T` among iterates `0, …, T`, and
the finite-dimensional formulation gives a squared-norm bound at an
iterate attaining the minimum.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course* (2004), Chapter 2.
-/

public section

open scoped Gradient SmoothConvex

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace GradientDescent

variable [CompleteSpace E]
variable {L : NNReal} {f : E → ℝ}

/-- For a smooth convex objective with positive `L` and global minimizer `xStar`, the squared
minimum gradient norm on the reciprocal-step window from `k` through `T` is at most
`4 L² ‖x0 - xStar‖² / ((k + 4) (T - k + 1))`. The bound combines sufficient decrease
on the window with the objective-gap estimate at iterate `k`. -/
theorem tail_min_gradient_norm_sq_le
    (hconv : ConvexOn ℝ Set.univ f)
    (hgrad : ∀ x : E, HasGradientAt f (∇ f x) x)
    (hgrad_lipschitz : LipschitzWith L (∇ f))
    (xStar : E) (hxStar : IsMinOn f Set.univ xStar) (x0 : E)
    (hL : 0 < (L : ℝ)) {k T : ℕ} (hkT : k ≤ T) :
    let traj := gradient_method f (fun _ ↦ 1 / (L : ℝ)) x0
    let tail := gradient_method f (fun _ ↦ 1 / (L : ℝ)) (traj k)
    minGradientNormAlongIterates f tail 0 (T - k) (Nat.zero_le (T - k)) ^ (2 : ℕ) ≤
      (4 * (L : ℝ) ^ (2 : ℕ) * ‖x0 - xStar‖ ^ (2 : ℕ)) /
        ((k + 4 : ℝ) * (T - k + 1 : ℝ)) := by
  let traj : ℕ → E := gradient_method f (fun _ ↦ 1 / (L : ℝ)) x0
  let tail : ℕ → E := gradient_method f (fun _ ↦ 1 / (L : ℝ)) (traj k)
  have hglb : IsGLB (Set.range f) (f xStar) := by
    rw [← Set.image_univ]
    exact IsMinOn.isGLB (Set.mem_univ xStar) hxStar
  have hwindow_pos : 0 < (T - k + 1 : ℝ) := by
    rw [← Nat.cast_sub hkT]
    positivity
  have hdesc :
      ∀ j : ℕ,
        (((1 / 2 : ℝ) / (L : ℝ)) * ‖∇ f (tail j)‖ ^ (2 : ℕ)) ≤
          f (tail j) - f (tail (j + 1)) :=
    value_drop_ge_of_inv_step hgrad hgrad_lipschitz (traj k) hL
  have htail_nonneg :
      0 ≤ minGradientNormAlongIterates f tail 0 (T - k) (Nat.zero_le (T - k)) :=
    minGradientNormAlongIterates.nonneg f tail (Nat.zero_le (T - k))
  have hroot :=
    GradientDescent.min_grad_norm_le_sqrt_of_isGLB
      (stepSize := fun _ ↦ 1 / (L : ℝ))
      (x0 := traj k) (f := f) (L := (L : ℝ)) (ω := (1 / 2 : ℝ))
      hglb hL (by norm_num) hdesc (T - k)
  have hgapk_nonneg : 0 ≤ f (traj k) - f xStar := by
    exact sub_nonneg.mpr ((isMinOn_univ_iff.mp hxStar) (traj k))
  have hsq_gap :
      minGradientNormAlongIterates f tail 0 (T - k) (Nat.zero_le (T - k)) ^ (2 : ℕ) ≤
        ((L : ℝ) * (f (traj k) - f xStar)) / (((1 / 2 : ℝ) * (T - k + 1 : ℝ))) := by
    have hroot' :
        minGradientNormAlongIterates f tail 0 (T - k) (Nat.zero_le (T - k)) ≤
          Real.sqrt
            (((L : ℝ) * (f (traj k) - f xStar)) /
              ((1 / 2 : ℝ) * (T - k + 1 : ℝ))) := by
      simpa only [tail, Nat.cast_sub hkT] using hroot
    have hinside_nonneg :
        0 ≤ ((L : ℝ) * (f (traj k) - f xStar)) / (((1 / 2 : ℝ) * (T - k + 1 : ℝ))) := by
      exact div_nonneg (mul_nonneg hL.le hgapk_nonneg)
        (mul_nonneg (by norm_num) hwindow_pos.le)
    exact (Real.le_sqrt htail_nonneg hinside_nonneg).1 hroot'
  have hgapk :
      f (traj k) - f xStar ≤
        (2 * (L : ℝ) * ‖x0 - xStar‖ ^ (2 : ℕ)) / (k + 4 : ℝ) :=
    inv_step_gap_le hconv hgrad hgrad_lipschitz xStar hxStar x0 hL k
  have hinside_le :
      ((L : ℝ) * (f (traj k) - f xStar)) / (((1 / 2 : ℝ) * (T - k + 1 : ℝ))) ≤
        (4 * (L : ℝ) ^ (2 : ℕ) * ‖x0 - xStar‖ ^ (2 : ℕ)) /
          ((k + 4 : ℝ) * (T - k + 1 : ℝ)) := by
    have hk4 : (0 : ℝ) < (k : ℝ) + 4 := by positivity
    calc
      ((L : ℝ) * (f (traj k) - f xStar)) / (((1 / 2 : ℝ) * (T - k + 1 : ℝ)))
          = (2 * (L : ℝ) * (f (traj k) - f xStar)) / (T - k + 1 : ℝ) := by
            field_simp [hwindow_pos.ne']
      _ ≤ (2 * (L : ℝ) *
            ((2 * (L : ℝ) * ‖x0 - xStar‖ ^ (2 : ℕ)) / (k + 4 : ℝ))) /
            (T - k + 1 : ℝ) := by
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hgapk (by positivity)) hwindow_pos.le
      _ = (4 * (L : ℝ) ^ (2 : ℕ) * ‖x0 - xStar‖ ^ (2 : ℕ)) /
            ((k + 4 : ℝ) * (T - k + 1 : ℝ)) := by
            field_simp [hwindow_pos.ne', hk4.ne']
            ring
  exact hsq_gap.trans hinside_le

end GradientDescent

namespace ConvexC1SeminormSmooth

variable [FiniteDimensional ℝ E]
variable {L : NNReal} {f : E → ℝ}

/-- For a smooth convex objective with positive `L` and global minimizer `xStar`, the squared
minimum gradient norm on the reciprocal-step window from `k` through `T` is at most
`4 L² ‖x0 - xStar‖² / ((k + 4) (T - k + 1))`. The bound combines sufficient decrease
on the window with the objective-gap estimate at iterate `k`. -/
theorem tail_min_gradient_norm_sq_le
    (hf : f ∈ Set.ofPred (ConvexC1SeminormSmooth (normSeminorm ℝ E) L)) (xStar x0 : E)
    (hxStar : IsMinOn f Set.univ xStar)
    (hL : 0 < (L : ℝ)) {k T : ℕ} (hkT : k ≤ T) :
    let traj := gradient_method f (fun _ ↦ 1 / (L : ℝ)) x0
    let tail := gradient_method f (fun _ ↦ 1 / (L : ℝ)) (traj k)
    minGradientNormAlongIterates f tail 0 (T - k) (Nat.zero_le (T - k)) ^ (2 : ℕ) ≤
      (4 * (L : ℝ) ^ (2 : ℕ) * ‖x0 - xStar‖ ^ (2 : ℕ)) /
        ((k + 4 : ℝ) * (T - k + 1 : ℝ)) :=
  GradientDescent.tail_min_gradient_norm_sq_le hf.convexOn hf.hasGradientAt hf.gradient_lipschitz
    xStar hxStar x0 hL hkT

/-- The midpoint choice `k = (T - 3) / 2` makes the tail-window
product dominate a quarter of `(T + 4) (T + 6)`. -/
theorem midpoint_window_product_ge_quarter_target
    {T : ℕ} (hT : 3 ≤ T) :
    let k := (T - 3) / 2
    ((T + 4 : ℝ) * (T + 6 : ℝ)) / 4 ≤ (k + 4 : ℝ) * (T - k + 1 : ℝ) := by
  let k : ℕ := (T - 3) / 2
  have hkT : k ≤ T := by
    dsimp [k]
    omega
  let r : ℕ := (T - 3) % 2
  have hr : r = 0 ∨ r = 1 := by
    have hr_lt : r < 2 := by
      dsimp [r]
      exact Nat.mod_lt _ (by decide)
    omega
  have hdecomp : T = 2 * k + r + 3 := by
    dsimp [k, r]
    have hmod := Nat.mod_add_div (T - 3) 2
    omega
  have hnat :
      (T + 4) * (T + 6) ≤ 4 * ((((T - 3) / 2 + 4) * (T - (T - 3) / 2 + 1)) : ℕ) := by
    -- Split on the parity of `T - 3` to evaluate the midpoint choice explicitly.
    rcases hr with hr | hr
    · have hT0 : T = 2 * k + 3 := by
        rw [hr] at hdecomp
        simpa using hdecomp
      rw [hT0]
      have hkdiv0 : (2 * k + 3 - 3) / 2 = k := by
        omega
      have hright0 : 2 * k + 3 - k + 1 = k + 4 := by
        omega
      rw [hkdiv0]
      rw [hright0]
      zify
      nlinarith
    · have hT1 : T = 2 * k + 4 := by
        rw [hr] at hdecomp
        simpa using hdecomp
      rw [hT1]
      have hkdiv1 : (2 * k + 4 - 3) / 2 = k := by
        omega
      have hright1 : 2 * k + 4 - k + 1 = k + 5 := by
        omega
      rw [hkdiv1]
      rw [hright1]
      zify
      nlinarith
  have hnat' :
      (T + 4) * (T + 6) ≤ 4 * ((k + 4) * (T - k + 1)) := by
    simpa [k] using hnat
  have hcast :
      ((T + 4 : ℝ) * (T + 6 : ℝ)) ≤
        4 * ((k + 4 : ℝ) * (((T - k + 1 : ℕ) : ℝ))) := by
    exact_mod_cast hnat'
  have hcast' :
      ((T + 4 : ℝ) * (T + 6 : ℝ)) ≤
        4 * ((k + 4 : ℝ) * (T - k + 1 : ℝ)) := by
    simpa [Nat.cast_sub hkT] using hcast
  nlinarith [hcast']

end ConvexC1SeminormSmooth

namespace GradientDescent

variable [CompleteSpace E]
variable {L : NNReal} {f : E → ℝ}

/-- For a whole-space convex objective with an everywhere witnessed `L`-Lipschitz gradient
and global minimizer `xStar`, the minimum gradient norm over iterates `0, …, T` with step
`1 / L` is at most `4 L ‖x0 - xStar‖ / √((T + 4)(T + 6))` for `T ≥ 3`. -/
theorem min_gradient_norm_le_inv_step_rate
    (hconv : ConvexOn ℝ Set.univ f)
    (hgrad : ∀ x : E, HasGradientAt f (∇ f x) x)
    (hgrad_lipschitz : LipschitzWith L (∇ f))
    (xStar : E) (hxStar : IsMinOn f Set.univ xStar)
    (x0 : E) {T : ℕ} (hT : 3 ≤ T) :
    minGradientNormAlongIterates f (gradient_method f (fun _ ↦ 1 / (L : ℝ)) x0) 0 T (Nat.zero_le T) ≤
      (4 * (L : ℝ) * ‖x0 - xStar‖) / Real.sqrt ((T + 4 : ℝ) * (T + 6 : ℝ)) := by
  let traj := gradient_method f (fun _ ↦ 1 / (L : ℝ)) x0
  by_cases hL0 : (L : ℝ) = 0
  · have hgrad_zero_at_minimizer : ∇ f xStar = 0 := hxStar.gradient_eq_zero
    have hgrad_zero : ∀ x : E, ∇ f x = 0 := by
      intro x
      have hdist := hgrad_lipschitz.dist_le_mul x xStar
      have hdist0 : dist (∇ f x) (∇ f xStar) = 0 := by
        apply le_antisymm
        · simpa [hL0] using hdist
        · exact dist_nonneg
      simpa [hgrad_zero_at_minimizer] using eq_of_dist_eq_zero hdist0
    have hwindow_zero : minGradientNormAlongIterates f traj 0 T (Nat.zero_le T) = 0 := by
      rcases minGradientNormAlongIterates.exists_eq f traj (Nat.zero_le T) with
        ⟨i, -, -, hi⟩
      rw [hi, hgrad_zero (traj i), norm_zero]
    -- In the degenerate `L = 0` case, the gradient field vanishes identically.
    change minGradientNormAlongIterates f traj 0 T (Nat.zero_le T) ≤ _
    rw [hwindow_zero]
    simp [hL0]
  · have hL : 0 < (L : ℝ) := by
      exact lt_of_le_of_ne (by exact_mod_cast L.2) (by simpa [eq_comm] using hL0)
    let k : ℕ := (T - 3) / 2
    have hkT : k ≤ T := by
      dsimp [k]
      omega
    have hwindow :
        minGradientNormAlongIterates f (gradient_method f (fun _ ↦ 1 / (L : ℝ)) (traj k))
          0 (T - k) (Nat.zero_le (T - k)) ^ (2 : ℕ) ≤
          (4 * (L : ℝ) ^ (2 : ℕ) * ‖x0 - xStar‖ ^ (2 : ℕ)) /
            ((k + 4 : ℝ) * (T - k + 1 : ℝ)) := by
      simpa [traj, k] using
        tail_min_gradient_norm_sq_le
          hconv hgrad hgrad_lipschitz xStar hxStar x0 hL hkT
    have hprod :
        ((T + 4 : ℝ) * (T + 6 : ℝ)) / 4 ≤ (k + 4 : ℝ) * (T - k + 1 : ℝ) := by
      simpa [k] using ConvexC1SeminormSmooth.midpoint_window_product_ge_quarter_target (T := T) hT
    let tail := gradient_method f (fun _ ↦ 1 / (L : ℝ)) (traj k)
    have hfull_nonneg : 0 ≤ minGradientNormAlongIterates f traj 0 T (Nat.zero_le T) :=
      minGradientNormAlongIterates.nonneg f traj (Nat.zero_le T)
    have htail_nonneg := minGradientNormAlongIterates.nonneg f tail (Nat.zero_le (T - k))
    have hfull_le_tail :
        minGradientNormAlongIterates f traj 0 T (Nat.zero_le T) ≤
          minGradientNormAlongIterates f tail 0 (T - k) (Nat.zero_le (T - k)) := by
      rcases minGradientNormAlongIterates.exists_eq f tail (Nat.zero_le (T - k)) with
        ⟨j, hj0, hjTk, hjEq⟩
      let i : ℕ := k + j
      have hiT : i ≤ T := by
        dsimp [i]
        omega
      have htail : tail j = traj i :=
        gradient_method_const_restart f (1 / (L : ℝ)) x0 k j
      have hnorm_eq :
          ‖∇ f (traj i)‖ = minGradientNormAlongIterates f tail 0 (T - k) (Nat.zero_le (T - k)) := by
        rw [hjEq]
        simp [htail]
      calc
        minGradientNormAlongIterates f traj 0 T (Nat.zero_le T) ≤ ‖∇ f (traj i)‖ := by
          exact minGradientNormAlongIterates.le f traj (Nat.zero_le T) (Nat.zero_le i) hiT
        _ = minGradientNormAlongIterates f tail 0 (T - k) (Nat.zero_le (T - k)) := hnorm_eq
    have hfull_sq_window :
        minGradientNormAlongIterates f traj 0 T (Nat.zero_le T) ^ (2 : ℕ) ≤
          (4 * (L : ℝ) ^ (2 : ℕ) * ‖x0 - xStar‖ ^ (2 : ℕ)) /
            ((k + 4 : ℝ) * (T - k + 1 : ℝ)) := by
      exact ((sq_le_sq₀ hfull_nonneg htail_nonneg).2 hfull_le_tail).trans hwindow
    have hfinal_window :
        (4 * (L : ℝ) ^ (2 : ℕ) * ‖x0 - xStar‖ ^ (2 : ℕ)) /
            ((k + 4 : ℝ) * (T - k + 1 : ℝ)) ≤
          (16 * (L : ℝ) ^ (2 : ℕ) * ‖x0 - xStar‖ ^ (2 : ℕ)) /
            ((T + 4 : ℝ) * (T + 6 : ℝ)) := by
      have hrecip :
          1 / ((k + 4 : ℝ) * (T - k + 1 : ℝ)) ≤
            1 / (((T + 4 : ℝ) * (T + 6 : ℝ)) / 4) :=
        one_div_le_one_div_of_le (by positivity) hprod
      have hnum_nonneg : 0 ≤ 4 * (L : ℝ) ^ (2 : ℕ) * ‖x0 - xStar‖ ^ (2 : ℕ) := by
        positivity
      have hmul := mul_le_mul_of_nonneg_left hrecip hnum_nonneg
      calc
        (4 * (L : ℝ) ^ (2 : ℕ) * ‖x0 - xStar‖ ^ (2 : ℕ)) /
            ((k + 4 : ℝ) * (T - k + 1 : ℝ)) ≤
          (4 * (L : ℝ) ^ (2 : ℕ) * ‖x0 - xStar‖ ^ (2 : ℕ)) *
            (1 / (((T + 4 : ℝ) * (T + 6 : ℝ)) / 4)) := by
              simpa [div_eq_mul_inv] using hmul
        _ = (16 * (L : ℝ) ^ (2 : ℕ) * ‖x0 - xStar‖ ^ (2 : ℕ)) /
              ((T + 4 : ℝ) * (T + 6 : ℝ)) := by
              field_simp
              ring
    let rhs : ℝ :=
      (4 * (L : ℝ) * ‖x0 - xStar‖) / Real.sqrt ((T + 4 : ℝ) * (T + 6 : ℝ))
    have hrhs_nonneg : 0 ≤ rhs := by
      dsimp [rhs]
      positivity
    have hrhs_sq :
        rhs ^ (2 : ℕ) =
          (16 * (L : ℝ) ^ (2 : ℕ) * ‖x0 - xStar‖ ^ (2 : ℕ)) /
            ((T + 4 : ℝ) * (T + 6 : ℝ)) := by
      dsimp [rhs]
      rw [div_pow, Real.sq_sqrt (by positivity)]
      ring
    have hsq :
        minGradientNormAlongIterates f traj 0 T (Nat.zero_le T) ^ (2 : ℕ) ≤ rhs ^ (2 : ℕ) := by
      rw [hrhs_sq]
      exact hfull_sq_window.trans hfinal_window
    exact (sq_le_sq₀ hfull_nonneg hrhs_nonneg).1 hsq

end GradientDescent

namespace ConvexC1SeminormSmooth

variable [FiniteDimensional ℝ E]
variable {L : NNReal} {f : E → ℝ}

/-- A finite-dimensional smooth convex objective in the norm seminorm class satisfies the
reciprocal-step minimum gradient norm bound on the inclusive window from zero to `T ≥ 3`. -/
theorem min_gradient_norm_le_inv_step_rate
    (hf : f ∈ Set.ofPred (ConvexC1SeminormSmooth (normSeminorm ℝ E) L))
    (xStar : E) (hxStar : IsMinOn f Set.univ xStar)
    (x0 : E) {T : ℕ} (hT : 3 ≤ T) :
    minGradientNormAlongIterates f (gradient_method f (fun _ ↦ 1 / (L : ℝ)) x0) 0 T (Nat.zero_le T) ≤
      (4 * (L : ℝ) * ‖x0 - xStar‖) / Real.sqrt ((T + 4 : ℝ) * (T + 6 : ℝ)) :=
  GradientDescent.min_gradient_norm_le_inv_step_rate hf.convexOn hf.hasGradientAt
    hf.gradient_lipschitz xStar hxStar x0 hT

/-- For a smooth convex objective on a finite-dimensional real inner-product space with global
minimizer `xStar`, gradient descent with step `1 / L` has an iterate among `0, …, T` with
squared gradient norm at most `16 L² ‖x0 - xStar‖² / ((T + 4) (T + 6))` when `T ≥ 3`.
For `L > 0` the estimate uses the minimum on the window starting at `(T - 3) / 2`.
For `L = 0` the gradient vanishes everywhere. -/
theorem exists_iterate_gradient_norm_sq_le
    (xStar : E) (x0 : E) {T : ℕ}
    (hf : f ∈ Set.ofPred (ConvexC1SeminormSmooth (normSeminorm ℝ E) L))
    (hxStar : IsMinOn f Set.univ xStar)
    (hT : 3 ≤ T) :
    ∃ i ≤ T,
      ‖∇ f (gradient_method f (fun _ ↦ 1 / (L : ℝ)) x0 i)‖ ^ (2 : ℕ) ≤
        (16 * (L : ℝ) ^ (2 : ℕ) * ‖x0 - xStar‖ ^ (2 : ℕ)) /
          ((T + 4 : ℝ) * (T + 6 : ℝ)) := by
  let traj : ℕ → E := gradient_method f (fun _ ↦ 1 / (L : ℝ)) x0
  by_cases hL0 : (L : ℝ) = 0
  · have hgrad_zero : ∀ x : E, ∇ f x = 0 := by
      intro x
      have hgradStar : ∇ f xStar = 0 := hf.gradient_eq_zero_of_isMinOn hxStar
      have hdist := hf.gradient_lipschitz.dist_le_mul x xStar
      have hdist_eq :
          dist (∇ f x) (∇ f xStar) = 0 := by
        apply le_antisymm
        · simpa [hL0] using hdist
        · exact dist_nonneg
      have hsame : ∇ f x = ∇ f xStar := eq_of_dist_eq_zero hdist_eq
      simpa [hgradStar] using hsame
    -- When `L = 0`, every gradient vanishes, so the zeroth iterate already satisfies the claim.
    refine ⟨0, Nat.zero_le T, ?_⟩
    have hrhs_zero :
        (16 * (L : ℝ) ^ (2 : ℕ) * ‖x0 - xStar‖ ^ (2 : ℕ)) /
            ((T + 4 : ℝ) * (T + 6 : ℝ)) = 0 := by
      simp [hL0]
    simp [gradient_method_zero, hgrad_zero x0, hrhs_zero]
  · have hL : 0 < (L : ℝ) := by
      exact lt_of_le_of_ne L.2 (fun h ↦ hL0 h.symm)
    let k : ℕ := (T - 3) / 2
    have hkT : k ≤ T := by
      dsimp [k]
      omega
    let tail := gradient_method f (fun _ ↦ 1 / (L : ℝ)) (traj k)
    have hwindow :
        minGradientNormAlongIterates f tail 0 (T - k) (Nat.zero_le (T - k)) ^ (2 : ℕ) ≤
          (4 * (L : ℝ) ^ (2 : ℕ) * ‖x0 - xStar‖ ^ (2 : ℕ)) /
            ((k + 4 : ℝ) * (T - k + 1 : ℝ)) := by
      exact tail_min_gradient_norm_sq_le hf xStar x0 hxStar hL hkT
    have hprod :
        ((T + 4 : ℝ) * (T + 6 : ℝ)) / 4 ≤ (k + 4 : ℝ) * (T - k + 1 : ℝ) := by
      exact midpoint_window_product_ge_quarter_target hT
    rcases minGradientNormAlongIterates.exists_eq
        f tail (Nat.zero_le (T - k)) with
      ⟨j, _, hjTk, hjEq⟩
    let i : ℕ := k + j
    have hiT : i ≤ T := by
      dsimp [i]
      omega
    have htail :
        tail j = traj i := by
      exact gradient_method_const_restart f (1 / (L : ℝ)) x0 k j
    have hmid :
        ‖∇ f (traj i)‖ ^ (2 : ℕ) ≤
          (4 * (L : ℝ) ^ (2 : ℕ) * ‖x0 - xStar‖ ^ (2 : ℕ)) /
            ((k + 4 : ℝ) * (T - k + 1 : ℝ)) := by
      -- Evaluate the tail-window minimum at the attaining index `j`.
      calc
        ‖∇ f (traj i)‖ ^ (2 : ℕ)
            = ‖∇ f (tail j)‖ ^ (2 : ℕ) := by
              rw [htail]
        _ = minGradientNormAlongIterates f tail 0 (T - k) (Nat.zero_le (T - k)) ^ (2 : ℕ) := by
              rw [← hjEq]
        _ ≤ (4 * (L : ℝ) ^ (2 : ℕ) * ‖x0 - xStar‖ ^ (2 : ℕ)) /
              ((k + 4 : ℝ) * (T - k + 1 : ℝ)) := hwindow
    have hfinal_window :
        (4 * (L : ℝ) ^ (2 : ℕ) * ‖x0 - xStar‖ ^ (2 : ℕ)) /
            ((k + 4 : ℝ) * (T - k + 1 : ℝ)) ≤
          (16 * (L : ℝ) ^ (2 : ℕ) * ‖x0 - xStar‖ ^ (2 : ℕ)) /
            ((T + 4 : ℝ) * (T + 6 : ℝ)) := by
      have hrecip :
          1 / ((k + 4 : ℝ) * (T - k + 1 : ℝ)) ≤
            1 / (((T + 4 : ℝ) * (T + 6 : ℝ)) / 4) :=
        one_div_le_one_div_of_le (by positivity) hprod
      have hnum_nonneg : 0 ≤ 4 * (L : ℝ) ^ (2 : ℕ) * ‖x0 - xStar‖ ^ (2 : ℕ) := by
        positivity
      have hmul := mul_le_mul_of_nonneg_left hrecip hnum_nonneg
      calc
        (4 * (L : ℝ) ^ (2 : ℕ) * ‖x0 - xStar‖ ^ (2 : ℕ)) /
            ((k + 4 : ℝ) * (T - k + 1 : ℝ))
            =
            (4 * (L : ℝ) ^ (2 : ℕ) * ‖x0 - xStar‖ ^ (2 : ℕ)) *
              (1 / ((k + 4 : ℝ) * (T - k + 1 : ℝ))) := by
              simp [div_eq_mul_inv]
        _ ≤ (4 * (L : ℝ) ^ (2 : ℕ) * ‖x0 - xStar‖ ^ (2 : ℕ)) *
              (1 / (((T + 4 : ℝ) * (T + 6 : ℝ)) / 4)) := hmul
        _ = (16 * (L : ℝ) ^ (2 : ℕ) * ‖x0 - xStar‖ ^ (2 : ℕ)) /
              ((T + 4 : ℝ) * (T + 6 : ℝ)) := by
              field_simp
              ring
    refine ⟨i, hiT, ?_⟩
    exact hmid.trans hfinal_window

end ConvexC1SeminormSmooth

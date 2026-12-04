/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

module

public import ReasLib.Optimization.Algorithms.GradientDescent.Iteration
public import ReasLib.Analysis.Calculus.Gradient.Hessian.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Order.LocalExtr
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Gradient descent on a planar quartic

The objective `x₁² / 2 + x₂⁴ / 4 - x₂² / 2` has a saddle at the origin and
strict local minima at `(0, -1)` and `(0, 1)`. Gradient descent starting at
`(1, 0)` stays on the horizontal axis for any step schedule. With unit steps
it reaches the saddle in one iteration and remains there.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization* (2004), Chapter 1.
-/

public section

open Filter
open scoped Gradient

noncomputable section

namespace QuarticSaddle

/-- The planar quartic objective
`f(x₁, x₂) = (1 / 2) x₁² + (1 / 4) x₂⁴ - (1 / 2) x₂²`. -/
@[expose] def objective (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * x 0 ^ 2 + (1 / 4 : ℝ) * x 1 ^ 4 - (1 / 2 : ℝ) * x 1 ^ 2

/-- The quartic objective has gradient
`(x₁, x₂^3 - x₂)`. -/
theorem hasGradientAt_objective (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt objective
      (EuclideanSpace.single 0 (x 0) + EuclideanSpace.single 1 (x 1 ^ 3 - x 1)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  change
    HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 2) ↦
        (1 / 2 : ℝ) * y 0 ^ 2 + (1 / 4 : ℝ) * y 1 ^ 4 - (1 / 2 : ℝ) * y 1 ^ 2)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)))
        (EuclideanSpace.single 0 (x 0) + EuclideanSpace.single 1 (x 1 ^ 3 - x 1)))
      x
  let proj0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let proj1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) proj0 x := by
    simpa [proj0] using (PiLp.hasFDerivAt_apply 2 x 0)
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) proj1 x := by
    simpa [proj1] using (PiLp.hasFDerivAt_apply 2 x 1)
  -- Differentiate the coordinate monomials and scale them by the objective coefficients.
  have hsq0 :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2) (((2 : ℝ) * x 0) • proj0) x := by
    simpa [two_nsmul, pow_succ, mul_comm, mul_left_comm, mul_assoc] using (h0.pow 2)
  have hpow4 :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 ^ 4) (((4 : ℝ) * x 1 ^ 3) • proj1) x := by
    simpa [pow_succ, pow_succ', mul_comm, mul_left_comm, mul_assoc] using (h1.pow 4)
  have hsq1 :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 ^ 2) (((2 : ℝ) * x 1) • proj1) x := by
    simpa [two_nsmul, pow_succ, mul_comm, mul_left_comm, mul_assoc] using (h1.pow 2)
  have hmain :
      HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin 2) ↦
          (1 / 2 : ℝ) * y 0 ^ 2 + (1 / 4 : ℝ) * y 1 ^ 4 - (1 / 2 : ℝ) * y 1 ^ 2)
        ((x 0) • proj0 + (x 1 ^ 3 - x 1) • proj1) x := by
    -- Assemble the Fréchet derivative from the three scalar polynomial pieces.
    simpa [sub_eq_add_neg, proj0, proj1, smul_add, add_smul, mul_smul, mul_assoc, mul_comm,
      mul_left_comm, add_comm, add_left_comm, add_assoc] using
      (hsq0.const_mul (1 / 2 : ℝ)).fun_add
        ((hpow4.const_mul (1 / 4 : ℝ)).fun_sub (hsq1.const_mul (1 / 2 : ℝ)))
  have hdual :
      (x 0) • proj0 + (x 1 ^ 3 - x 1) • proj1 =
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)))
          (EuclideanSpace.single 0 (x 0) + EuclideanSpace.single 1 (x 1 ^ 3 - x 1)) := by
    -- The coordinate linear form is exactly the inner-product pairing with the gradient vector.
    ext y
    have hinner0 : inner ℝ (EuclideanSpace.single 0 (x 0)) y = (x 0) * y 0 := by
      simpa using (EuclideanSpace.inner_single_left 0 (x 0) y)
    have hinner1 :
        inner ℝ (EuclideanSpace.single 1 (x 1 ^ 3 - x 1)) y = (x 1 ^ 3 - x 1) * y 1 := by
      simpa using (EuclideanSpace.inner_single_left 1 (x 1 ^ 3 - x 1) y)
    rw [InnerProductSpace.toDual_apply_apply, inner_add_left, hinner0, hinner1]
    simp [proj0, proj1]
  exact hmain.congr_fderiv hdual

/-- With unit steps from `(1, 0)`, every iterate with positive index is the origin. -/
private lemma unit_step_eq_origin_succ (k : ℕ) :
    gradient_method objective (fun _ : ℕ ↦ (1 : ℝ))
      (EuclideanSpace.single 0 (1 : ℝ)) (k + 1) = (0 : EuclideanSpace ℝ (Fin 2)) := by
  induction k with
  | zero =>
      -- The first unit step subtracts the gradient `(1, 0)` from the start point `(1, 0)`.
      rw [gradient_method_succ, gradient_method_zero]
      have hgrad :
          ∇ objective (EuclideanSpace.single 0 (1 : ℝ)) = (EuclideanSpace.single 0 (1 : ℝ)) := by
        have hgrad_raw :=
          (hasGradientAt_objective (EuclideanSpace.single 0 (1 : ℝ))).gradient
        have hcoord0 :
            (∇ objective (EuclideanSpace.single 0 (1 : ℝ))) (0 : Fin 2) = 1 := by
          simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v (0 : Fin 2)) hgrad_raw
        have hcoord1 :
            (∇ objective (EuclideanSpace.single 0 (1 : ℝ))) (1 : Fin 2) = 0 := by
          simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v (1 : Fin 2)) hgrad_raw
        ext i
        fin_cases i <;> simp [hcoord0, hcoord1]
      rw [hgrad]
      ext i
      fin_cases i <;> simp
  | succ k hk =>
      -- Once the trajectory reaches the origin, the vanishing gradient keeps it there.
      rw [gradient_method_succ, hk]
      have hgrad0 : ∇ objective (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by
        have hgrad_raw :=
          (hasGradientAt_objective (0 : EuclideanSpace ℝ (Fin 2))).gradient
        have hcoord0 :
            (∇ objective (0 : EuclideanSpace ℝ (Fin 2))) (0 : Fin 2) = 0 := by
          simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v (0 : Fin 2)) hgrad_raw
        have hcoord1 :
            (∇ objective (0 : EuclideanSpace ℝ (Fin 2))) (1 : Fin 2) = 0 := by
          simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v (1 : Fin 2)) hgrad_raw
        ext i
        fin_cases i <;> simp [hcoord0, hcoord1]
      simp [hgrad0]

/-- Along the vertical axis, the objective restricts to the polynomial `(1 / 4) t^4 - (1 / 2) t^2`. -/
private lemma objective_vertical_axis (t : ℝ) :
    objective (EuclideanSpace.single 1 t) =
      (1 / 4 : ℝ) * t ^ 4 - (1 / 2 : ℝ) * t ^ 2 := by
  -- Restricting to `(0, t)` kills the first-coordinate term.
  simp [objective]

/-- The objective on the vertical axis is strictly below its value at the origin for `0 < t < 1`. -/
private lemma objective_vertical_axis_lt_origin
    {t : ℝ} (hpos : 0 < t) (hone : t < 1) :
    objective (EuclideanSpace.single 1 t) <
      objective (0 : EuclideanSpace ℝ (Fin 2)) := by
  have ht_sq_pos : 0 < t ^ 2 := by
    positivity
  have ht_sq_lt_one : t ^ 2 < 1 := by
    nlinarith
  -- The scalar slice equals `t^2 ((1/4) t^2 - 1/2)`, which is negative when `0 < t < 1`.
  rw [objective_vertical_axis]
  simp [objective]
  nlinarith [ht_sq_pos, ht_sq_lt_one]

-- Proof sketch: along the trajectory started at `(1, 0)` with unit step size, the second
-- coordinate stays equal to `0` because the second gradient component is `x₂^3 - x₂`, while the
-- first coordinate is sent from `1` to `0` in one step and then remains there. This makes the
-- iterate sequence eventually constant at `(0, 0)`.
/-- For
`f(x₁, x₂) = (1 / 2) x₁² + (1 / 4) x₂⁴ - (1 / 2) x₂²`, the unit-step gradient method started at
`(1, 0)` converges to `(0, 0)`. -/
theorem unit_step_tendsto_origin :
    Tendsto
      (gradient_method objective (fun _ : ℕ ↦ (1 : ℝ))
        (EuclideanSpace.single 0 (1 : ℝ)))
      atTop (nhds (0 : EuclideanSpace ℝ (Fin 2))) := by
  -- The trajectory is eventually constant because every iterate with index at least `1` is `0`.
  refine tendsto_atTop_of_eventually_const (i₀ := 1) ?_
  intro n hn
  rcases Nat.exists_eq_add_of_le hn with ⟨k, rfl⟩
  simpa [Nat.add_comm] using unit_step_eq_origin_succ k

-- Proof sketch: the polynomial objective has gradient `(x₁, x₂^3 - x₂)`, which vanishes at
-- `(0, 0)`.
/-- The quartic objective has zero gradient at the origin. -/
theorem origin_hasGradientAt_zero :
    HasGradientAt objective 0 (0 : EuclideanSpace ℝ (Fin 2)) := by
  -- Evaluate the explicit gradient formula at the origin.
  convert hasGradientAt_objective (0 : EuclideanSpace ℝ (Fin 2)) using 1
  ext i
  fin_cases i <;> simp

-- Proof sketch: compare the values of `objective` along the line `(0, t)`
-- for small nonzero `t`, where the objective becomes negative.
/-- The origin is not a local minimum of the quartic objective. -/
theorem origin_not_isLocalMin :
    ¬ IsLocalMin objective (0 : EuclideanSpace ℝ (Fin 2)) := by
  intro hmin
  let g : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hmin' : IsLocalMin objective (g 0) := by
    simpa [g] using hmin
  have hcont : ContinuousAt g 0 := by
    -- The vertical-axis parameterization is continuous scalar multiplication.
    have hconst : Continuous (fun _ : ℝ ↦ EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) :=
      continuous_const
    exact (continuous_id.fun_smul hconst).continuousAt
  have hg :
      ∀ t : ℝ, g t = EuclideanSpace.single (1 : Fin 2) t := by
    intro t
    ext i
    fin_cases i <;> simp [g]
  have hcomp :
      (objective ∘ g) =
        fun t : ℝ ↦ objective (EuclideanSpace.single (1 : Fin 2) t) := by
    funext t
    simp [Function.comp, hg t]
  have hslice :
      IsLocalMin
        (fun t : ℝ ↦ objective (EuclideanSpace.single (1 : Fin 2) t))
        0 := by
    -- Any local minimum at the origin would restrict to a local minimum on the vertical axis.
    simpa [hcomp] using hmin'.comp_continuous hcont
  have hset :
      {t : ℝ |
          objective (EuclideanSpace.single (1 : Fin 2) 0) ≤
            objective (EuclideanSpace.single (1 : Fin 2) t)} ∈
        nhds (0 : ℝ) := hslice
  rcases Metric.mem_nhds_iff.mp hset with ⟨ε, hε, hεmem⟩
  let t : ℝ := min (ε / 2) (1 / 2)
  have ht_pos : 0 < t := by
    dsimp [t]
    have hε_half : 0 < ε / 2 := by
      positivity
    positivity
  have ht_lt_one : t < 1 := by
    have hhalf : (1 / 2 : ℝ) < 1 := by
      norm_num
    dsimp [t]
    exact (min_lt_iff.mpr (Or.inr hhalf))
  have ht_mem : t ∈ Metric.ball (0 : ℝ) ε := by
    have ht_lt_eps : t < ε := by
      dsimp [t]
      calc
        min (ε / 2) (1 / 2) ≤ ε / 2 := min_le_left _ _
        _ < ε := by
          nlinarith
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos ht_pos] using ht_lt_eps
  have hlocal :
      objective (EuclideanSpace.single (1 : Fin 2) 0) ≤
        objective (EuclideanSpace.single (1 : Fin 2) t) :=
    hεmem ht_mem
  have hstrict :
      objective (EuclideanSpace.single (1 : Fin 2) t) <
        objective (0 : EuclideanSpace ℝ (Fin 2)) :=
    objective_vertical_axis_lt_origin ht_pos ht_lt_one
  -- The local-minimum inequality contradicts the explicit nearby point with strictly smaller value.
  simpa using (not_lt_of_ge hlocal) hstrict

/-- Unit gradient steps for the quartic from `(1, 0)` converge to the origin, a stationary
point that is not a local minimum. -/
theorem unit_step_tendsto_nonminimizing_stationary_point :
    Tendsto
      (gradient_method objective (fun _ : ℕ ↦ (1 : ℝ))
        (EuclideanSpace.single 0 (1 : ℝ)))
      atTop (nhds (0 : EuclideanSpace ℝ (Fin 2))) ∧
      HasGradientAt objective 0 (0 : EuclideanSpace ℝ (Fin 2)) ∧
      ¬ IsLocalMin objective (0 : EuclideanSpace ℝ (Fin 2)) := by
  exact ⟨unit_step_tendsto_origin,
    origin_hasGradientAt_zero,
    origin_not_isLocalMin⟩

/-- The quartic objective has gradient `(x₁, x₂^3 - x₂)`. -/
theorem gradient_objective_eq (x : EuclideanSpace ℝ (Fin 2)) :
    ∇ objective x =
      EuclideanSpace.single 0 (x 0) + EuclideanSpace.single 1 (x 1 ^ 3 - x 1) := by
  exact (hasGradientAt_objective x).gradient

/-- The coordinate map `(x₁, x₂) ↦ (x₁, x₂^3 - x₂)` has derivative given by the
diagonal matrix `diag(1, 3 x₂² - 1)`. -/
private lemma hasFDerivAt_explicit_gradient (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 2) ↦
        EuclideanSpace.single 0 (y 0) + EuclideanSpace.single 1 (y 1 ^ 3 - y 1))
      (LinearMap.toContinuousLinearMap
        ((!![1, 0; 0, 3 * x 1 ^ 2 - 1] : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin))
      x := by
  let proj0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let proj1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) proj0 x := by
    simpa [proj0] using (PiLp.hasFDerivAt_apply 2 x 0)
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) proj1 x := by
    simpa [proj1] using (PiLp.hasFDerivAt_apply 2 x 1)
  -- The second coordinate differentiates to `3 x₂² - 1`.
  have hcube :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 ^ 3) (((3 : ℝ) * x 1 ^ 2) • proj1) x := by
    simpa [pow_succ, pow_succ', mul_comm, mul_left_comm, mul_assoc] using (h1.pow 3)
  have hcoord1 :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 ^ 3 - y 1)
        (((3 : ℝ) * x 1 ^ 2 - 1) • proj1) x := by
    simpa [sub_eq_add_neg, proj1, smul_add, add_smul, mul_smul, mul_assoc, mul_comm,
      mul_left_comm, add_comm, add_left_comm, add_assoc] using hcube.fun_sub h1
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
  intro i
  fin_cases i
  · change HasFDerivWithinAt
        (fun y : EuclideanSpace ℝ (Fin 2) ↦
          (EuclideanSpace.single 0 (y 0) + EuclideanSpace.single 1 (y 1 ^ 3 - y 1)).ofLp 0)
        ((PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0).comp
          (LinearMap.toContinuousLinearMap
            ((!![1, 0; 0, 3 * x 1 ^ 2 - 1] : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin)))
        Set.univ x
    have hfun0 :
        (fun y : EuclideanSpace ℝ (Fin 2) ↦
          (EuclideanSpace.single 0 (y 0) + EuclideanSpace.single 1 (y 1 ^ 3 - y 1)).ofLp 0) =
          fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 := by
      funext y
      simp
    rw [hfun0]
    have hcomp0 :
        proj0.comp
          (LinearMap.toContinuousLinearMap
            ((!![1, 0; 0, 3 * x 1 ^ 2 - 1] : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin)) =
          proj0 := by
      ext y
      simp [proj0, Matrix.toEuclideanLin, dotProduct, Fin.sum_univ_two]
    exact (h0.hasFDerivWithinAt).congr_fderiv hcomp0.symm
  · change HasFDerivWithinAt
        (fun y : EuclideanSpace ℝ (Fin 2) ↦
          (EuclideanSpace.single 0 (y 0) + EuclideanSpace.single 1 (y 1 ^ 3 - y 1)).ofLp 1)
        ((PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1).comp
          (LinearMap.toContinuousLinearMap
            ((!![1, 0; 0, 3 * x 1 ^ 2 - 1] : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin)))
        Set.univ x
    have hfun1 :
        (fun y : EuclideanSpace ℝ (Fin 2) ↦
          (EuclideanSpace.single 0 (y 0) + EuclideanSpace.single 1 (y 1 ^ 3 - y 1)).ofLp 1) =
          fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 ^ 3 - y 1 := by
      funext y
      simp
    rw [hfun1]
    have hcomp1 :
        proj1.comp
          (LinearMap.toContinuousLinearMap
            ((!![1, 0; 0, 3 * x 1 ^ 2 - 1] : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin)) =
          ((3 : ℝ) * x 1 ^ 2 - 1) • proj1 := by
      ext y
      simp [proj1, Matrix.toEuclideanLin, dotProduct, Fin.sum_univ_two]
    exact (hcoord1.hasFDerivWithinAt).congr_fderiv hcomp1.symm

/-- The derivative of the quartic gradient at `x` is represented by
`diag(1, 3 x₂² - 1)` in the standard basis. -/
private lemma hasFDerivAt_gradient_objective (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (∇ objective)
      (LinearMap.toContinuousLinearMap
        ((!![1, 0; 0, 3 * x 1 ^ 2 - 1] : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin))
      x := by
  have hfun :
      (∇ objective) =
        (fun y : EuclideanSpace ℝ (Fin 2) ↦
          EuclideanSpace.single 0 (y 0) + EuclideanSpace.single 1 (y 1 ^ 3 - y 1)) := by
    funext y
    exact gradient_objective_eq y
  -- Rewrite to the explicit gradient map and differentiate that polynomial map directly.
  rw [hfun]
  exact hasFDerivAt_explicit_gradient x

/-- The Hessian of the quartic objective is the diagonal matrix
`diag(1, 3 x₂² - 1)`. -/
theorem hessian_objective_eq (x : EuclideanSpace ℝ (Fin 2)) :
    ConvexAnalysis.hessian objective x =
      !![1, 0; 0, 3 * x 1 ^ 2 - 1] := by
  apply Matrix.toEuclideanLin.injective
  have hgrad :
      fderiv ℝ (∇ objective) x =
        LinearMap.toContinuousLinearMap
          ((!![1, 0; 0, 3 * x 1 ^ 2 - 1] : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin) := by
    exact (hasFDerivAt_gradient_objective x).fderiv
  -- Compare the Hessian operator with the derivative of the explicit gradient map.
  calc
    (ConvexAnalysis.hessian objective x).toEuclideanLin =
        (hessian objective x).toLinearMap :=
      hessianMatrix_toEuclideanLin objective x
    _ = ((!![1, 0; 0, 3 * x 1 ^ 2 - 1] : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin) := by
      rw [hessian_def]
      exact (ContinuousLinearMap.toLinearMap_eq_iff_eq_toContinuousLinearMap _ _).2 hgrad

/-- Stationarity of the quartic forces the scalar equations
`x₁ = 0` and `x₂^3 - x₂ = 0`. -/
private lemma stationary_coordinates {x : EuclideanSpace ℝ (Fin 2)}
    (h : HasGradientAt objective 0 x) :
    x 0 = 0 ∧ x 1 ^ 3 - x 1 = 0 := by
  have hgrad : ∇ objective x = 0 := h.gradient
  -- Read off the two scalar equations from the explicit gradient formula.
  have hcoord0 : x 0 = 0 := by
    have hexp0 : (∇ objective x) 0 = x 0 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0)
        (gradient_objective_eq x)
    have hzero0 : (∇ objective x) 0 = 0 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hgrad
    exact hexp0.symm.trans hzero0
  have hcoord1 : x 1 ^ 3 - x 1 = 0 := by
    have hexp1 : (∇ objective x) 1 = x 1 ^ 3 - x 1 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1)
        (gradient_objective_eq x)
    have hzero1 : (∇ objective x) 1 = 0 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hgrad
    exact hexp1.symm.trans hzero1
  exact ⟨hcoord0, hcoord1⟩

-- Proof sketch: the quartic polynomial is differentiable everywhere, so the stationary
-- condition `HasGradientAt objective 0 x` is equivalent to
-- `∇ objective x = 0`. Combine this with
-- `gradient_objective_eq`, solve
-- `x₁ = 0` and `x₂^3 - x₂ = x₂ (x₂^2 - 1) = 0`, and identify the resulting three points with the
-- points `(0, 0)`, `(0, -1)`, and `(0, 1)`.
/-- The stationary points of the quartic objective are exactly `(0, 0)`, `(0, -1)`, and
`(0, 1)`. -/
theorem stationary_iff (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt objective 0 x ↔
      x = 0 ∨ x = EuclideanSpace.single (1 : Fin 2) (-1 : ℝ) ∨
        x = EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  constructor
  · intro h
    obtain ⟨hx0, hx1⟩ := stationary_coordinates h
    have hfactor : x 1 * (x 1 ^ 2 - 1) = 0 := by
      nlinarith [hx1]
    rcases mul_eq_zero.mp hfactor with hx1zero | hsq
    · -- The vanishing second coordinate identifies the origin.
      left
      ext i
      fin_cases i <;> simp [hx0, hx1zero]
    · have hsquare : x 1 ^ 2 = 1 := by
        linarith
      have hsign : x 1 = 1 ∨ x 1 = -1 := by
        have hsquare' : x 1 ^ 2 = (1 : ℝ) ^ 2 := by
          simpa using hsquare
        simpa using (sq_eq_sq_iff_eq_or_eq_neg.mp hsquare')
      rcases hsign with hx1one | hx1neg
      · right
        right
        ext i
        fin_cases i <;> simp [hx0, hx1one]
      · right
        left
        ext i
        fin_cases i <;> simp [hx0, hx1neg]
  · intro hx
    rcases hx with rfl | rfl | rfl
    · -- The explicit gradient formula vanishes at the origin.
      convert hasGradientAt_objective (0 : EuclideanSpace ℝ (Fin 2)) using 1
      ext i
      fin_cases i <;> simp
    · -- The explicit gradient formula vanishes at `(0, -1)`.
      convert hasGradientAt_objective (EuclideanSpace.single (1 : Fin 2) (-1 : ℝ)) using 1
      ext i
      fin_cases i <;> norm_num
    · -- The explicit gradient formula vanishes at `(0, 1)`.
      convert hasGradientAt_objective (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) using 1
      ext i
      fin_cases i <;> norm_num

/-- The real diagonal matrix with entries `1` and `2` is positive definite. -/
private lemma side_hessian_posDef :
    ((!![1, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℝ).PosDef) := by
  -- The matrix is diagonal with strictly positive diagonal entries.
  have hdiag :
      (!![1, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal ![1, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
  rw [hdiag]
  exact Matrix.PosDef.diagonal (n := Fin 2) (R := ℝ) (d := ![1, 2]) (by
    intro i
    fin_cases i <;> norm_num)

/-- If `s² = 1`, there is a positive radius within which the quartic has strictly larger
value at every point distinct from `(0, s)`. -/
private lemma side_strict_local_min (s : ℝ) (hs : s ^ 2 = 1) :
    let a := EuclideanSpace.single (1 : Fin 2) s
    ∃ ε > 0, ∀ ⦃y : EuclideanSpace ℝ (Fin 2)⦄, y ≠ a → dist y a < ε →
      objective a < objective y := by
  let a := EuclideanSpace.single (1 : Fin 2) s
  have hs' : s ^ 2 = (1 : ℝ) ^ 2 := by simpa using hs
  have hstationary : HasGradientAt objective 0 a := by
    apply (stationary_iff a).2
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs' with h | h
    · exact Or.inr (Or.inr (by simp [a, h]))
    · exact Or.inr (Or.inl (by simp [a, h]))
  have hgradDiff := (hasFDerivAt_gradient_objective a).differentiableAt
  have hessian_eq : ConvexAnalysis.hessian objective a = !![1, 0; 0, 2] := by
    have ha : a 1 = s := by simp [a]
    rw [hessian_objective_eq, ha, hs]
    norm_num
  have hpos : (ConvexAnalysis.hessian objective a).PosDef := by
    rw [hessian_eq]
    exact side_hessian_posDef
  obtain ⟨ε, hε, hmin⟩ :=
    ConvexAnalysis.strict_local_minimizer_of_hessian_posDef hstationary hgradDiff hpos
  exact ⟨ε, hε, fun y ↦ hmin y⟩

/-- The point `(0, -1)` is a strict local minimum of the quartic objective. -/
theorem neg_side_strict_local_min :
    ∃ ε > 0, ∀ ⦃y : EuclideanSpace ℝ (Fin 2)⦄,
      y ≠ EuclideanSpace.single (1 : Fin 2) (-1 : ℝ) →
      dist y (EuclideanSpace.single (1 : Fin 2) (-1 : ℝ)) < ε →
      objective (EuclideanSpace.single (1 : Fin 2) (-1 : ℝ)) < objective y := by
  exact side_strict_local_min (-1) (by norm_num)

/-- The point `(0, 1)` is a strict local minimum of the quartic objective. -/
theorem pos_side_strict_local_min :
    ∃ ε > 0, ∀ ⦃y : EuclideanSpace ℝ (Fin 2)⦄,
      y ≠ EuclideanSpace.single (1 : Fin 2) (1 : ℝ) →
      dist y (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) < ε →
      objective (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) < objective y := by
  exact side_strict_local_min 1 (by norm_num)

/-- For any real step schedule, the quartic gradient method started at `(1, 0)` stays
on the horizontal axis `x₂ = 0`. -/
theorem gradient_method_axis_invariant
    (stepSize : ℕ → ℝ) (k : ℕ) :
    (gradient_method objective stepSize
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) k) 1 = 0 := by
  induction k with
  | zero =>
      -- The prescribed initial point is `(1, 0)`.
      rw [gradient_method_zero]
      norm_num
  | succ k hk =>
      let xk := gradient_method objective stepSize (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) k
      have hgradcoord : (∇ objective xk) 1 = 0 := by
        -- On the axis `x₂ = 0`, the second gradient component vanishes as well.
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) (gradient_objective_eq xk)
        have hexp1 : (∇ objective xk) 1 = xk 1 ^ 3 - xk 1 := by
          simpa using this
        have hxk1 : xk 1 = 0 := hk
        have hcoord_rhs : xk 1 ^ 3 - xk 1 = 0 := by
          simp [hxk1]
        exact hexp1.trans hcoord_rhs
      rw [gradient_method_succ]
      -- The update subtracts a multiple of the zero second gradient component.
      change xk 1 - stepSize k * (∇ objective xk) 1 = 0
      rw [show xk 1 = 0 from hk, hgradcoord]
      ring

end QuarticSaddle

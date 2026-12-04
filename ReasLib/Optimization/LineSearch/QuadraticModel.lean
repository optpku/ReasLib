/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import ReasLib.Optimization.LineSearch.ProfileDeriv
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import ReasLib.Analysis.InnerProductSpace.OperatorBounds

/-!
# Quadratic upper bound for a line-search profile

For a twice continuously differentiable objective, the restriction to a search line
has a second derivative given by the Hessian quadratic form in the search direction.
A global Hessian operator-norm bound `Mbar` bounds the profile above by its affine
Taylor approximation at zero plus `(Mbar / 2) * β ^ 2 * ‖d‖ ^ 2` at every real step `β`.
-/

public section

open Filter InnerProductSpace

namespace LineSearch

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f : E → ℝ}

/-- The first derivative within the unit interval of the profile in direction `α • d`
at zero is `α * inner ℝ (gradient f x) d`. -/
private theorem iteratedDerivWithin_one_profile_zero
    (hC2 : ContDiff ℝ 2 f) (x : E) (d : E) (α : ℝ) :
    iteratedDerivWithin 1 (profile f x (α • d)) (Set.uIcc (0 : ℝ) 1) 0 =
      α * inner ℝ (gradient f x) d := by
  let φ : ℝ → ℝ := profile f x (α • d)
  have hs : UniqueDiffOn ℝ (Set.uIcc (0 : ℝ) 1) := by
    simpa [Set.uIcc_of_le zero_le_one] using uniqueDiffOn_Icc (show (0 : ℝ) < 1 by norm_num)
  have h0_mem : (0 : ℝ) ∈ Set.uIcc (0 : ℝ) 1 := by
    exact Set.mem_uIcc_of_le le_rfl zero_le_one
  have hTraceContDiffAt :
      ContDiffAt ℝ 2 (fun t : ℝ ↦ x + t • (α • d)) 0 := by
    -- The affine trace is smooth.
    simpa using (contDiff_const.add (contDiff_id.smul_const (α • d))).contDiffAt
  have hf_contDiffAt :
      ContDiffAt ℝ 2 f (x + (0 : ℝ) • (α • d)) := by
    simpa [zero_smul] using (hC2.contDiffAt (x := x))
  have hφ_contDiffAt : ContDiffAt ℝ 2 φ 0 := by
    -- Compose `f` with the affine trace and specialize at the base point.
    change ContDiffAt ℝ 2 (f ∘ fun t : ℝ ↦ x + t • (α • d)) 0
    exact hf_contDiffAt.comp 0 hTraceContDiffAt
  have hDiff0 : DifferentiableAt ℝ f x :=
    (hC2.contDiffAt (x := x)).differentiableAt (by norm_num)
  calc
    iteratedDerivWithin 1 φ (Set.uIcc (0 : ℝ) 1) 0 = iteratedDeriv 1 φ 0 := by
      exact iteratedDerivWithin_eq_iteratedDeriv hs (hφ_contDiffAt.of_le (by norm_num)) h0_mem
    _ = deriv φ 0 := by simp [iteratedDeriv_one]
    _ = α * inner ℝ (gradient f x) d := by
      -- Evaluate the derivative of the one-dimensional profile at the base point.
      change deriv (profile f x (α • d)) 0 =
        α * inner ℝ (gradient f x) d
      simpa [zero_smul, inner_smul_right, mul_comm, real_inner_comm] using
        deriv_lineSearchObjective_apply f x (α • d) 0 (by simpa [zero_smul] using hDiff0)

/-- For a twice continuously differentiable objective, the second derivative within the unit
interval of the profile in direction `α • d` is the Hessian quadratic form on `d` at the
corresponding point, scaled by `α²`. -/
private theorem iteratedDerivWithin_two_profile
    (hC2 : ContDiff ℝ 2 f) (x : E) (d : E) (α t : ℝ)
    (ht : t ∈ Set.uIcc (0 : ℝ) 1) :
    iteratedDerivWithin 2 (profile f x (α • d)) (Set.uIcc (0 : ℝ) 1) t =
      α ^ (2 : ℕ) * inner ℝ d ((fderiv ℝ (gradient f) (x + t • (α • d))) d) := by
  let φ : ℝ → ℝ := profile f x (α • d)
  let γ : ℝ → E := fun s ↦ x + s • (α • d)
  have hs : UniqueDiffOn ℝ (Set.uIcc (0 : ℝ) 1) := by
    simpa [Set.uIcc_of_le zero_le_one] using uniqueDiffOn_Icc (show (0 : ℝ) < 1 by norm_num)
  have hTraceContDiffAt : ContDiffAt ℝ 2 γ t := by
    -- The affine trace stays smooth at every point of the unit interval.
    simpa [γ] using (contDiff_const.add (contDiff_id.smul_const (α • d))).contDiffAt
  have hf_contDiffAt : ContDiffAt ℝ 2 f (γ t) := hC2.contDiffAt (x := γ t)
  have hφ_contDiffAt : ContDiffAt ℝ 2 φ t := by
    -- The scalar profile inherits `C²` regularity from `f`.
    change ContDiffAt ℝ 2 (f ∘ γ) t
    exact hf_contDiffAt.comp t hTraceContDiffAt
  have htrace_deriv : HasDerivAt γ (α • d) t := by
    -- Differentiate the affine trace directly.
    simpa [γ, one_smul] using ((hasDerivAt_id' t).smul_const (α • d)).const_add x
  have hdiff : ∀ s : ℝ, DifferentiableAt ℝ f (γ s) := fun s ↦
    (hC2.contDiffAt (x := γ s)).differentiableAt (by norm_num)
  have hderiv_eventually :
      deriv φ =ᶠ[nhds t] fun s ↦ inner ℝ (gradient f (γ s)) (α • d) := by
    -- The derivative bridge holds at every point of the trace.
    filter_upwards with s
    change deriv (profile f x (α • d)) s =
      inner ℝ (gradient f (γ s)) (α • d)
    exact deriv_lineSearchObjective_apply f x (α • d) s (hdiff s)
  have hgrad_contDiffAt : ContDiffAt ℝ 1 (gradient f) (γ t) := by
    -- `gradient f` is `C¹` because `f` is `C²`.
    change ContDiffAt ℝ 1 (((toDual ℝ E).symm) ∘ (fderiv ℝ f)) (γ t)
    exact
      (LinearIsometryEquiv.contDiff ((toDual ℝ E).symm)).contDiffAt.comp (γ t)
        hf_contDiffAt.fderiv_right_succ
  have hgrad_trace_deriv :
      HasDerivAt (gradient f ∘ γ)
        ((fderiv ℝ (gradient f) (γ t)) (α • d)) t := by
    -- Chain the derivative of the gradient with the derivative of the trace.
    exact hgrad_contDiffAt.differentiableAt_one.hasFDerivAt.comp_hasDerivAt t htrace_deriv
  have hinner_deriv :
      HasDerivAt (fun s ↦ inner ℝ (gradient f (γ s)) (α • d))
        (inner ℝ ((fderiv ℝ (gradient f) (γ t)) (α • d)) (α • d)) t := by
    -- Differentiate the pairing with the fixed direction.
    simpa [Function.comp, γ] using
      hgrad_trace_deriv.inner ℝ (hasDerivAt_const t (α • d))
  have hderiv_deriv :
      HasDerivAt (deriv φ)
        (inner ℝ ((fderiv ℝ (gradient f) (γ t)) (α • d)) (α • d)) t := by
    exact hinner_deriv.congr_of_eventuallyEq hderiv_eventually
  have hsecond :
      iteratedDeriv 2 φ t =
        inner ℝ ((fderiv ℝ (gradient f) (γ t)) (α • d)) (α • d) := by
    -- Identify the second iterated derivative with the derivative of `deriv φ`.
    calc
      iteratedDeriv 2 φ t = deriv (deriv φ) t := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
      _ = inner ℝ ((fderiv ℝ (gradient f) (γ t)) (α • d)) (α • d) := hderiv_deriv.deriv
  calc
    iteratedDerivWithin 2 φ (Set.uIcc (0 : ℝ) 1) t = iteratedDeriv 2 φ t := by
      exact iteratedDerivWithin_eq_iteratedDeriv hs hφ_contDiffAt ht
    _ = inner ℝ ((fderiv ℝ (gradient f) (γ t)) (α • d)) (α • d) := hsecond
    _ = α ^ (2 : ℕ) * inner ℝ d ((fderiv ℝ (gradient f) (γ t)) d) := by
      rw [ContinuousLinearMap.map_smul, inner_smul_left, inner_smul_right]
      simp [pow_two, mul_assoc, real_inner_comm]

/-- For a twice continuously differentiable objective with a global Hessian operator-norm
bound `Mbar`, the line-search profile lies below its first-order expansion at zero plus
`(Mbar / 2) * β ^ 2 * ‖d‖ ^ 2` for every real step `β`. -/
theorem profile_upper_bound_of_hessian_norm_le
    (Mbar : ℝ)
    (_hMbar_nonneg : 0 ≤ Mbar)
    (hC2 : ContDiff ℝ 2 f)
    (hHessianBound : ∀ y : E, ‖fderiv ℝ (gradient f) y‖ ≤ Mbar)
    (x : E) (d : E) (β : ℝ) :
    profile f x d β ≤
      profile f x d 0 + β * inner ℝ (gradient f x) d +
        (Mbar / 2) * β ^ (2 : ℕ) * ‖d‖ ^ (2 : ℕ) := by
  -- Rescale the search ray to the unit interval and keep the Taylor remainder explicit.
  let φ : ℝ → ℝ := profile f x (β • d)
  have hTraceContDiff :
      ContDiff ℝ 2 (fun t : ℝ ↦ x + t • (β • d)) := by
    simpa using (contDiff_const.add (contDiff_id.smul_const (β • d)))
  have hφC2 : ContDiffOn ℝ 2 φ (Set.uIcc (0 : ℝ) 1) := by
    change ContDiffOn ℝ 2 (f ∘ fun t : ℝ ↦ x + t • (β • d)) (Set.uIcc (0 : ℝ) 1)
    exact (hC2.contDiffOn (s := Set.univ)).comp hTraceContDiff.contDiffOn (by
      intro t ht
      simp)
  obtain ⟨ξ, hξ, hTaylor⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv
      (f := φ) (x := 1) (x₀ := 0) (n := 1) zero_ne_one hφC2
  have hξu : ξ ∈ Set.uIcc (0 : ℝ) 1 := by
    exact ⟨le_of_lt hξ.1, le_of_lt hξ.2⟩
  have hsecond_bound :
      iteratedDeriv 2 φ ξ ≤ β ^ (2 : ℕ) * (Mbar * ‖d‖ ^ (2 : ℕ)) := by
    calc
      iteratedDeriv 2 φ ξ =
          iteratedDerivWithin 2 φ (Set.uIcc (0 : ℝ) 1) ξ := by
            symm
            exact iteratedDerivWithin_eq_iteratedDeriv
              (by
                simpa [Set.uIcc_of_le zero_le_one] using
                  uniqueDiffOn_Icc (show (0 : ℝ) < 1 by norm_num))
              (by
                change ContDiffAt ℝ 2 (f ∘ fun t : ℝ ↦ x + t • (β • d)) ξ
                exact (hC2.contDiffAt (x := x + ξ • (β • d))).comp ξ
                  hTraceContDiff.contDiffAt)
              hξu
      _ = β ^ (2 : ℕ) * inner ℝ d ((fderiv ℝ (gradient f) (x + ξ • (β • d))) d) := by
            rw [iteratedDerivWithin_two_profile hC2 x d β ξ hξu]
      _ ≤ β ^ (2 : ℕ) * (Mbar * ‖d‖ ^ (2 : ℕ)) := by
            gcongr
            rw [real_inner_comm]
            exact (ContinuousLinearMap.inner_apply_bounds_of_norm_le
              _ Mbar (hHessianBound _) d).2
  have hfirst :
      iteratedDerivWithin 1 φ (Set.uIcc (0 : ℝ) 1) 0 =
        β * inner ℝ (gradient f x) d :=
    iteratedDerivWithin_one_profile_zero hC2 x d β
  have hTaylor' :
      φ 1 =
        φ 0 + β * inner ℝ (gradient f x) d + iteratedDeriv 2 φ ξ / 2 := by
    -- Expand the first-order Taylor polynomial and isolate the remainder.
    have hbase :
        φ 1 - taylorWithinEval φ 1 (Set.uIcc (0 : ℝ) 1) 0 1 = iteratedDeriv 2 φ ξ / 2 := by
      simpa [pow_two] using hTaylor
    rw [taylorWithinEval_succ, taylor_within_zero_eval] at hbase
    rw [hfirst] at hbase
    norm_num at hbase
    have hbase' :
        φ 1 - (φ 0 + β * inner ℝ (gradient f x) d) = iteratedDeriv 2 φ ξ / 2 := by
      simpa using hbase
    calc
      φ 1 = (φ 1 - (φ 0 + β * inner ℝ (gradient f x) d)) +
          (φ 0 + β * inner ℝ (gradient f x) d) := by ring
      _ = iteratedDeriv 2 φ ξ / 2 + (φ 0 + β * inner ℝ (gradient f x) d) := by
            rw [hbase']
      _ = φ 0 + β * inner ℝ (gradient f x) d + iteratedDeriv 2 φ ξ / 2 := by ring
  calc
    profile f x d β = φ 1 := by
      simp only [φ, profile_apply, one_smul]
    _ = φ 0 + β * inner ℝ (gradient f x) d + iteratedDeriv 2 φ ξ / 2 := hTaylor'
    _ ≤ φ 0 + β * inner ℝ (gradient f x) d +
          (β ^ (2 : ℕ) * (Mbar * ‖d‖ ^ (2 : ℕ))) / 2 := by
            gcongr
    _ = profile f x d 0 + β * inner ℝ (gradient f x) d +
          (Mbar / 2) * β ^ (2 : ℕ) * ‖d‖ ^ (2 : ℕ) := by
            simp only [φ, profile_zero]
            ring

end LineSearch

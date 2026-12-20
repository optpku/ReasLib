/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.Gradient.Hessian.Lipschitz
public import ReasLib.Optimization.Algorithms.Newton.QuadraticModel
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cubic remainder bounds for Newton's quadratic model

On a convex domain with an `L`-Lipschitz Hessian, the absolute difference
between the objective at `y` and the second-order Taylor model based at
`x` is at most `(L / 6) ‖y - x‖³`. Integrating along the segment from
`x` to `y` expresses this error in terms of the change in the Hessian.

The module also gives the whole-space version for functions with a
globally Lipschitz Hessian.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course* (2004), Chapters 1 and 4.
-/

public section

noncomputable section

universe u

open scoped Gradient

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

namespace HessianLipschitzOn

variable {L : NNReal} {𝓕 : Set E} {f : E → ℝ}

/-- The increment of a function along a feasible segment is the integral of its gradient
paired with the displacement. -/
private theorem segment_scalar_integral_eq (hf : HessianLipschitzOn L 𝓕 f)
    (x y : E) (hx : x ∈ 𝓕) (hy : y ∈ 𝓕) :
    f y - f x = ∫ t in 0..1, inner ℝ (∇ f (AffineMap.lineMap x y t)) (y - x) := by
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  have hmaps : Set.MapsTo (AffineMap.lineMap x y) (Set.Icc (0 : ℝ) 1) 𝓕 :=
    fun _ ht ↦ hf.convex.lineMap_mem hx hy ht
  have hline : Continuous (AffineMap.lineMap x y : ℝ → E) := AffineMap.lineMap_continuous
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ f (AffineMap.lineMap x y s))
        (inner ℝ (∇ f (AffineMap.lineMap x y t)) (y - x)) t := by
    intro t ht
    rw [Set.uIcc_of_le h01] at ht
    have hdiff := (hf.contDiffAt (hmaps ht)).differentiableAt (by norm_num)
    exact (hdiff.hasFDerivAt.comp_hasDerivAt t AffineMap.hasDerivAt_lineMap).congr_deriv
      inner_gradient_left.symm
  have hcont : ContinuousOn (fun t : ℝ ↦ inner ℝ (∇ f (AffineMap.lineMap x y t)) (y - x))
      (Set.Icc (0 : ℝ) 1) :=
    (hf.continuousOn_gradient.comp hline.continuousOn hmaps).inner continuousOn_const
  symm
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable_of_Icc h01)

/-- The first-order remainder of the gradient paired with the displacement is the integral
of the change in the Hessian quadratic form up to the parameter `u` of the feasible segment. -/
private theorem segment_gradient_pair_remainder_eq_integral (hf : HessianLipschitzOn L 𝓕 f)
    (x y : E) (hx : x ∈ 𝓕) (hy : y ∈ 𝓕) (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    inner ℝ (∇ f (AffineMap.lineMap x y u)) (y - x) - inner ℝ (∇ f x) (y - x) -
        u * inner ℝ (hessian f x (y - x)) (y - x) =
      ∫ t in 0..u, inner ℝ ((hessian f (AffineMap.lineMap x y t) - hessian f x) (y - x)) (y - x) := by
  let d : E := y - x
  let ψ : ℝ → ℝ := fun t ↦ inner ℝ (∇ f (AffineMap.lineMap x y t)) d
  let θ : ℝ → ℝ := fun t ↦ inner ℝ (hessian f (AffineMap.lineMap x y t) d) d
  have hmaps : Set.MapsTo (AffineMap.lineMap x y) (Set.uIcc (0 : ℝ) u) 𝓕 := by
    intro t ht
    rw [Set.uIcc_of_le hu.1] at ht
    exact hf.convex.lineMap_mem hx hy ⟨ht.1, ht.2.trans hu.2⟩
  have hline : Continuous (AffineMap.lineMap x y : ℝ → E) := AffineMap.lineMap_continuous
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) u,
      HasDerivAt (fun s : ℝ ↦ ψ s - s * θ 0) (θ t - θ 0) t := by
    intro t ht
    have hpair : HasDerivAt ψ (θ t) t :=
      hasDerivAt_inner_gradient_lineMap f (hf.contDiffAt (hmaps ht))
    apply (hpair.sub ((hasDerivAt_id t).mul_const (θ 0))).congr_deriv
    rw [one_mul]
  have hcontθ : ContinuousOn θ (Set.uIcc (0 : ℝ) u) :=
    ((hf.continuousOn_hessian.comp hline.continuousOn hmaps).clm_apply
      continuousOn_const).inner continuousOn_const
  have hint : IntervalIntegrable (fun t : ℝ ↦ θ t - θ 0) MeasureTheory.volume 0 u :=
    (hcontθ.sub continuousOn_const).intervalIntegrable
  -- Integrate after subtracting the linearization at the base point.
  calc
    _ = (ψ u - u * θ 0) - (ψ 0 - 0 * θ 0) := by
      simp only [ψ, θ, d, AffineMap.lineMap_apply_zero, zero_mul, sub_zero]
      ring
    _ = ∫ t in 0..u, (θ t - θ 0) :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).symm
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro t _
      simp [θ, inner_sub_left, d]

/-- The second-order Taylor remainder along a feasible segment is the iterated integral
of the change in the Hessian quadratic form from its value at the base point. -/
private theorem second_order_remainder_eq_double_integral (hf : HessianLipschitzOn L 𝓕 f)
    (x y : E) (hx : x ∈ 𝓕) (hy : y ∈ 𝓕) :
    f y - f x - inner ℝ (∇ f x) (y - x) -
        (1 / 2 : ℝ) * inner ℝ (hessian f x (y - x)) (y - x) =
      ∫ u in 0..1, ∫ t in 0..u,
        inner ℝ ((hessian f (AffineMap.lineMap x y t) - hessian f x) (y - x)) (y - x) := by
  let d : E := y - x
  let ψ : ℝ → ℝ := fun t ↦ inner ℝ (∇ f (AffineMap.lineMap x y t)) d
  let θ : ℝ := inner ℝ (hessian f x d) d
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  have hmaps : Set.MapsTo (AffineMap.lineMap x y) (Set.Icc (0 : ℝ) 1) 𝓕 :=
    fun _ ht ↦ hf.convex.lineMap_mem hx hy ht
  have hline : Continuous (AffineMap.lineMap x y : ℝ → E) := AffineMap.lineMap_continuous
  have hcontψ : ContinuousOn ψ (Set.Icc (0 : ℝ) 1) :=
    (hf.continuousOn_gradient.comp hline.continuousOn hmaps).inner continuousOn_const
  have hintψ : IntervalIntegrable ψ MeasureTheory.volume 0 1 :=
    hcontψ.intervalIntegrable_of_Icc h01
  have hintConst : IntervalIntegrable (fun _ : ℝ ↦ ψ 0) MeasureTheory.volume 0 1 :=
    continuous_const.intervalIntegrable 0 1
  have hintLin : IntervalIntegrable (fun u : ℝ ↦ u * θ) MeasureTheory.volume 0 1 :=
    (continuous_id.mul continuous_const).intervalIntegrable 0 1
  calc
    _ = ∫ u in 0..1, (ψ u - ψ 0 - u * θ) := by
      rw [segment_scalar_integral_eq hf x y hx hy]
      rw [show inner ℝ (∇ f x) (y - x) = ψ 0 by simp [ψ, d]]
      rw [show inner ℝ (hessian f x (y - x)) (y - x) = θ by rfl]
      rw [intervalIntegral.integral_sub (hintψ.sub hintConst) hintLin]
      rw [intervalIntegral.integral_sub hintψ hintConst]
      rw [intervalIntegral.integral_const, intervalIntegral.integral_mul_const, integral_id]
      ring
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le h01] at hu
      simpa only [ψ, θ, d, AffineMap.lineMap_apply_zero] using
        segment_gradient_pair_remainder_eq_integral hf x y hx hy u hu

/-- On the unit segment, the change in the Hessian quadratic form in direction `y - x` is
bounded by the Hessian Lipschitz constant times the segment parameter times `‖y - x‖³`. -/
private theorem segment_hessian_quadratic_bound
    (hf : HessianLipschitzOn L 𝓕 f) (x y : E) (hx : x ∈ 𝓕) (hy : y ∈ 𝓕)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    |inner ℝ ((hessian f (AffineMap.lineMap x y s) - hessian f x) (y - x)) (y - x)| ≤
      (L : ℝ) * s * ‖y - x‖ ^ (3 : ℕ) := by
  let d : E := y - x
  have hnorm : ‖hessian f (AffineMap.lineMap x y s) - hessian f x‖ ≤ (L : ℝ) * (s * ‖d‖) := by
    simpa only [AffineMap.lineMap_apply_module', add_sub_cancel_right, norm_smul,
      Real.norm_of_nonneg hs.1, d] using hf.norm_sub_le (hf.convex.lineMap_mem hx hy hs) hx
  calc
    |inner ℝ ((hessian f (AffineMap.lineMap x y s) - hessian f x) d) d|
      ≤ ‖(hessian f (AffineMap.lineMap x y s) - hessian f x) d‖ * ‖d‖ :=
        abs_real_inner_le_norm _ _
    _ ≤ (‖hessian f (AffineMap.lineMap x y s) - hessian f x‖ * ‖d‖) * ‖d‖ :=
      mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ ≤ ((L : ℝ) * (s * ‖d‖) * ‖d‖) * ‖d‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
        (norm_nonneg _)
    _ = (L : ℝ) * s * ‖d‖ ^ (3 : ℕ) := by ring

/-- For points `x, y` of a domain with `L`-Lipschitz Hessian, the absolute error of the
second-order Taylor model of `f` based at `x` is at most `(L / 6) * ‖y - x‖³`. -/
theorem secondOrderTaylorModel_error_le
    (hf : HessianLipschitzOn L 𝓕 f)
    (x y : E) (hx : x ∈ 𝓕) (hy : y ∈ 𝓕) :
    |f y - secondOrderTaylorModelAt f x y| ≤
      ((L : ℝ) / 6) * ‖y - x‖ ^ (3 : ℕ) := by
  let d : E := y - x
  let r : ℝ → ℝ := fun u ↦
    inner ℝ (∇ f (AffineMap.lineMap x y u)) d - inner ℝ (∇ f x) d -
      u * inner ℝ (hessian f x d) d
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  have hmaps : Set.MapsTo (AffineMap.lineMap x y) (Set.Icc (0 : ℝ) 1) 𝓕 :=
    fun _ ht ↦ hf.convex.lineMap_mem hx hy ht
  have hline : Continuous (AffineMap.lineMap x y : ℝ → E) := AffineMap.lineMap_continuous
  have hcont_r : ContinuousOn r (Set.Icc (0 : ℝ) 1) := by
    have hcontGrad := hf.continuousOn_gradient.comp hline.continuousOn hmaps
    have hlin : ContinuousOn (fun u : ℝ ↦ u * inner ℝ (hessian f x d) d) (Set.Icc (0 : ℝ) 1) :=
      continuousOn_id.mul continuousOn_const
    exact ((hcontGrad.inner continuousOn_const).sub continuousOn_const).sub hlin
  have hint_r : IntervalIntegrable r MeasureTheory.volume 0 1 :=
    hcont_r.intervalIntegrable_of_Icc h01
  have hint_bound :
      IntervalIntegrable (fun u : ℝ ↦ (((L : ℝ) / 2) * ‖d‖ ^ (3 : ℕ)) * u ^ (2 : ℕ))
        MeasureTheory.volume 0 1 :=
    (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable 0 1
  have houter :
      f y - secondOrderTaylorModelAt f x y = ∫ u in 0..1, r u := by
    rw [secondOrderTaylorModelAt_apply]
    have hmodel :
        f y - (f x + inner ℝ (∇ f x) d + (1 / 2 : ℝ) * inner ℝ (hessian f x d) d) =
          f y - f x - inner ℝ (∇ f x) d - (1 / 2 : ℝ) * inner ℝ (hessian f x d) d := by
      ring
    change f y - (f x + inner ℝ (∇ f x) d + (1 / 2 : ℝ) * inner ℝ (hessian f x d) d) = _
    rw [hmodel, second_order_remainder_eq_double_integral hf x y hx hy]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le h01] at hu
    exact (segment_gradient_pair_remainder_eq_integral hf x y hx hy u hu).symm
  have hr_bound :
      ∀ u ∈ Set.Icc (0 : ℝ) 1,
        |r u| ≤ (((L : ℝ) / 2) * ‖d‖ ^ (3 : ℕ)) * u ^ (2 : ℕ) := by
    intro u hu
    have hintInner :
        IntervalIntegrable
          (fun s : ℝ ↦ inner ℝ ((hessian f (AffineMap.lineMap x y s) - hessian f x) d) d)
          MeasureTheory.volume 0 u := by
      have hmaps' : Set.MapsTo (AffineMap.lineMap x y) (Set.uIcc (0 : ℝ) u) 𝓕 := by
        intro s hs
        rw [Set.uIcc_of_le hu.1] at hs
        exact hmaps ⟨hs.1, hs.2.trans hu.2⟩
      have hcontH := (hf.continuousOn_hessian.comp hline.continuousOn hmaps').sub
        (continuousOn_const (c := hessian f x))
      exact ((hcontH.clm_apply (continuousOn_const (c := d))).inner
        (continuousOn_const (c := d))).intervalIntegrable
    have hintMajorant :
        IntervalIntegrable (fun s : ℝ ↦ (L : ℝ) * s * ‖d‖ ^ (3 : ℕ))
          MeasureTheory.volume 0 u :=
      ((continuous_const.mul continuous_id).mul continuous_const).intervalIntegrable 0 u
    have hmono :
        ∫ s in 0..u, |inner ℝ ((hessian f (AffineMap.lineMap x y s) - hessian f x) d) d|
          ≤ ∫ s in 0..u, (L : ℝ) * s * ‖d‖ ^ (3 : ℕ) := by
      -- Bound the inner Hessian remainder by the cubic Lipschitz majorant on `[0,u]`.
      refine intervalIntegral.integral_mono_on hu.1 hintInner.norm hintMajorant ?_
      intro s hs
      exact segment_hessian_quadratic_bound hf x y hx hy
        ⟨hs.1, hs.2.trans hu.2⟩
    have hremainder :
        r u =
          ∫ s in 0..u, inner ℝ ((hessian f (AffineMap.lineMap x y s) - hessian f x) d) d := by
      exact segment_gradient_pair_remainder_eq_integral hf x y hx hy u hu
    -- Estimate the inner remainder by integrating the cubic majorant on `[0,u]`.
    calc
      |r u|
        = |∫ s in 0..u, inner ℝ ((hessian f (AffineMap.lineMap x y s) - hessian f x) d) d| := by
            rw [hremainder]
      _ ≤ ∫ s in 0..u, |inner ℝ ((hessian f (AffineMap.lineMap x y s) - hessian f x) d) d| := by
            exact intervalIntegral.abs_integral_le_integral_abs (f := fun s : ℝ ↦
              inner ℝ ((hessian f (AffineMap.lineMap x y s) - hessian f x) d) d) hu.1
      _ ≤ ∫ s in 0..u, (L : ℝ) * s * ‖d‖ ^ (3 : ℕ) := hmono
      _ = (((L : ℝ) / 2) * ‖d‖ ^ (3 : ℕ)) * u ^ (2 : ℕ) := by
            calc
              ∫ s in 0..u, (L : ℝ) * s * ‖d‖ ^ (3 : ℕ)
                = ∫ s in 0..u, ((L : ℝ) * ‖d‖ ^ (3 : ℕ)) * s := by
                    congr with s
                    ring
              _ = ((L : ℝ) * ‖d‖ ^ (3 : ℕ)) * (u ^ (2 : ℕ) / 2) := by
                    rw [intervalIntegral.integral_const_mul, integral_id]
                    ring
              _ = (((L : ℝ) / 2) * ‖d‖ ^ (3 : ℕ)) * u ^ (2 : ℕ) := by
                    ring
  have hmono_outer :
      ∫ u in 0..1, |r u| ≤
        ∫ u in 0..1, (((L : ℝ) / 2) * ‖d‖ ^ (3 : ℕ)) * u ^ (2 : ℕ) := by
    -- Apply the pointwise quadratic remainder bound on the full outer interval.
    refine intervalIntegral.integral_mono_on (show (0 : ℝ) ≤ 1 by norm_num)
      hint_r.norm hint_bound ?_
    intro u hu
    exact hr_bound u hu
  -- Integrate the pointwise bound `|r(u)| ≤ (L / 2) ‖d‖³ u²` and compute `∫₀¹ u² = 1 / 3`.
  calc
    |f y - secondOrderTaylorModelAt f x y| = |∫ u in 0..1, r u| := by
      rw [houter]
    _ ≤ ∫ u in 0..1, |r u| := by
      exact intervalIntegral.abs_integral_le_integral_abs (f := r) (show (0 : ℝ) ≤ 1 by norm_num)
    _ ≤ ∫ u in 0..1, (((L : ℝ) / 2) * ‖d‖ ^ (3 : ℕ)) * u ^ (2 : ℕ) := hmono_outer
    _ = ((L : ℝ) / 6) * ‖d‖ ^ (3 : ℕ) := by
          rw [intervalIntegral.integral_const_mul, integral_pow]
          ring
    _ = ((L : ℝ) / 6) * ‖y - x‖ ^ (3 : ℕ) := by
          simp [d]

end HessianLipschitzOn

namespace HasLipschitzContinuousHessian

variable {M : NNReal} {f : E → ℝ}

/-- For `f ∈ C22[M]`, the absolute error at `y` of the second-order Taylor model based at
`x` is at most `(M / 6) ‖y - x‖³`. -/
theorem secondOrderTaylorModel_error_le
    (hf : f ∈ Set.ofPred (HasLipschitzContinuousHessian M))
    (x y : E) :
    |f y - secondOrderTaylorModelAt f x y| ≤
      ((M : ℝ) / 6) * ‖y - x‖ ^ (3 : ℕ) := by
  exact HessianLipschitzOn.secondOrderTaylorModel_error_le
    (HasLipschitzContinuousHessian.hessianLipschitzOn_univ (hf := hf))
    x y (Set.mem_univ x) (Set.mem_univ y)

end HasLipschitzContinuousHessian

end

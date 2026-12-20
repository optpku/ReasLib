/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Grönwall's integral inequality

For interval-integrable functions on `[0, T]`, a pointwise bound of the form
`f(t) ≤ g(t) + C ∫₀ᵗ f(s) ds`, with `C > 0`, bounds the primitive of `f` by
the convolution of `g` with the exponential kernel `exp(C(t - s))`. Substituting
the primitive estimate gives a bound on `f` itself. For constant forcing `G`,
this simplifies to `f(t) ≤ G exp(Ct)`.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 26.
-/

public section

open MeasureTheory Set intervalIntegral

namespace ODE

/-- The exponential kernel `x ↦ exp (C * (t - x))` has derivative equal to `-C` times itself. -/
private lemma hasDerivAt_exp_kernel (C t x : ℝ) :
    HasDerivAt (fun y ↦ Real.exp (C * (t - y))) (-C * Real.exp (C * (t - x))) x := by
  -- Differentiate the affine exponent and compose with `Real.exp`.
  have haffine : HasDerivAt (fun y ↦ C * (t - y)) (-C) x := by
    simpa using ((hasDerivAt_id x).const_sub t).const_mul C
  simpa only [mul_comm] using haffine.exp

/-- The derivative of the weight `x ↦ exp (-C * x)` equals `-C` times the weight. -/
private lemma deriv_exp_neg_mul (C x : ℝ) :
    deriv (fun y ↦ Real.exp (-C * y)) x = -C * Real.exp (-C * x) := by
  simpa only [zero_sub, mul_neg, neg_mul] using (hasDerivAt_exp_kernel C 0 x).deriv

/-- For nonnegative `C` and `t`, the weight `x ↦ exp (-C * x)` is absolutely continuous on
`0..t`. -/
private lemma absolutelyContinuousOnInterval_exp_neg_mul {t C : ℝ} (_ht : 0 ≤ t) (_hC : 0 ≤ C) :
    AbsolutelyContinuousOnInterval (fun x ↦ Real.exp (-C * x)) 0 t :=
  ((contDiff_const.mul contDiff_id).exp.contDiffOn).absolutelyContinuousOnInterval

/-- For `t ≥ 0` and `C ≥ 0`, integration by parts expresses the integral of
`exp (-C * x) * f x` on `0..t` as the weighted endpoint value of the primitive of `f`
plus `C` times its weighted integral. -/
private lemma integral_exp_neg_mul_eq {f : ℝ → ℝ} {t C : ℝ}
    (ht : 0 ≤ t) (hC : 0 ≤ C) (hf : IntervalIntegrable f volume 0 t) :
    let F := fun u ↦ ∫ s in 0..u, f s
    ∫ x in 0..t, Real.exp (-C * x) * f x
      = Real.exp (-C * t) * F t + C * (∫ x in 0..t, Real.exp (-C * x) * F x) := by
  let F := fun u ↦ ∫ s in 0..u, f s
  let w := fun x ↦ Real.exp (-C * x)
  have hF_ac : AbsolutelyContinuousOnInterval F 0 t :=
    hf.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp [ht])
  have hw_ac : AbsolutelyContinuousOnInterval w 0 t :=
    absolutelyContinuousOnInterval_exp_neg_mul ht hC
  have hleft :
      ∫ x in 0..t, w x * deriv F x = ∫ x in 0..t, w x * f x := by
    -- Replace the derivative of the primitive by the original integrand a.e.
    apply intervalIntegral.integral_congr_ae
    filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hf] with x hx
    intro hx_mem
    change w x * deriv (fun u ↦ ∫ s in 0..u, f s) x = w x * f x
    rw [(hx (uIoc_subset_uIcc hx_mem) 0 left_mem_uIcc).deriv]
  have hright :
      ∫ x in 0..t, deriv w x * F x = (-C) * ∫ x in 0..t, w x * F x := by
    -- Rewrite the derivative of the exponential weight and pull out the constant factor.
    calc
      ∫ x in 0..t, deriv w x * F x
          = ∫ x in 0..t, (-C) * (w x * F x) := by
              apply intervalIntegral.integral_congr_ae
              filter_upwards with x _
              change deriv (fun y ↦ Real.exp (-C * y)) x * F x = (-C) * (w x * F x)
              rw [deriv_exp_neg_mul, mul_assoc]
      _ = (-C) * ∫ x in 0..t, w x * F x := by
            rw [intervalIntegral.integral_const_mul]
  -- Combine integration by parts with the two derivative identifications.
  calc
    ∫ x in 0..t, Real.exp (-C * x) * f x
        = ∫ x in 0..t, w x * deriv F x := by
            simpa [w] using hleft.symm
    _ = w t * F t - w 0 * F 0 - ∫ x in 0..t, deriv w x * F x := by
          exact hw_ac.integral_mul_deriv_eq_deriv_mul hF_ac
    _ = w t * F t + C * (∫ x in 0..t, w x * F x) := by
          rw [hright]
          simp [F, w, neg_mul]
    _ = Real.exp (-C * t) * F t + C * (∫ x in 0..t, Real.exp (-C * x) * F x) := by
          simp [w]

/-- For `T ≥ 0` and `C > 0`, suppose `f` and `g` are interval integrable on `0..T` and
`f` is bounded above pointwise on `[0,T]` by `g` plus `C` times its primitive. Then the
primitive of `f` is bounded above there by the exponential convolution with `g`. -/
theorem gronwall_primitive_le
    {f g : ℝ → ℝ} {T C : ℝ}
    (hT : 0 ≤ T) (hC : 0 < C)
    (hf : IntervalIntegrable f volume 0 T)
    (hg : IntervalIntegrable g volume 0 T)
    (hfg : ∀ t ∈ Icc 0 T, f t ≤ g t + C * (∫ s in 0..t, f s)) :
    ∀ t ∈ Icc 0 T, ∫ s in 0..t, f s ≤ ∫ s in 0..t, Real.exp (C * (t - s)) * g s := by
  intro t ht
  let F := fun u ↦ ∫ s in 0..u, f s
  let w := fun x ↦ Real.exp (-C * x)
  have hf_t : IntervalIntegrable f volume 0 t := by
    refine hf.mono_set' ?_
    intro x hx
    rw [uIoc_of_le ht.1] at hx
    rw [uIoc_of_le hT]
    exact ⟨hx.1, le_trans hx.2 ht.2⟩
  have hg_t : IntervalIntegrable g volume 0 t := by
    refine hg.mono_set' ?_
    intro x hx
    rw [uIoc_of_le ht.1] at hx
    rw [uIoc_of_le hT]
    exact ⟨hx.1, le_trans hx.2 ht.2⟩
  have hF_ac : AbsolutelyContinuousOnInterval F 0 t :=
    hf_t.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp [ht.1])
  have hw_cont : ContinuousOn w (uIcc 0 t) := by
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hF_cont : ContinuousOn F (uIcc 0 t) := hF_ac.continuousOn
  have hwf : IntervalIntegrable (fun x ↦ w x * f x) volume 0 t :=
    hf_t.continuousOn_mul hw_cont
  have hwg : IntervalIntegrable (fun x ↦ w x * g x) volume 0 t :=
    hg_t.continuousOn_mul hw_cont
  have hwF : IntervalIntegrable (fun x ↦ w x * F x) volume 0 t :=
    (hF_cont.intervalIntegrable).continuousOn_mul hw_cont
  have hweighted :
      ∫ x in 0..t, w x * f x ≤
        (∫ x in 0..t, w x * g x) + C * (∫ x in 0..t, w x * F x) := by
    -- Integrate the pointwise hypothesis against the positive weight `w`.
    have hmono :
        ∀ x ∈ Icc 0 t, w x * f x ≤ w x * g x + C * (w x * F x) := by
      intro x hx
      have hxT : x ∈ Icc 0 T := ⟨hx.1, le_trans hx.2 ht.2⟩
      have hw_nonneg : 0 ≤ w x := (Real.exp_pos _).le
      nlinarith [mul_le_mul_of_nonneg_left (hfg x hxT) hw_nonneg]
    have hraw :=
      intervalIntegral.integral_mono_on ht.1 hwf (hwg.add (hwF.const_mul C)) hmono
    rw [intervalIntegral.integral_add hwg (hwF.const_mul C),
      intervalIntegral.integral_const_mul] at hraw
    change
      ∫ x in 0..t, w x * f x ≤
        (∫ x in 0..t, w x * g x) + C * (∫ x in 0..t, w x * F x)
    exact hraw
  have hparts : (∫ x in 0..t, w x * f x) =
      Real.exp (-C * t) * F t + C * (∫ x in 0..t, w x * F x) :=
    integral_exp_neg_mul_eq ht.1 hC.le hf_t
  have hprimitiveWeighted : Real.exp (-C * t) * F t ≤ ∫ x in 0..t, w x * g x := by
    -- The identical `C * ∫ w * F` term cancels from both sides.
    rw [hparts] at hweighted
    exact le_of_add_le_add_right hweighted
  have hscaled :
      F t ≤ Real.exp (C * t) * ∫ x in 0..t, w x * g x := by
    -- Multiply by `exp (C * t)` and use `exp (C * t) * exp (-C * t) = 1`.
    have hmul := mul_le_mul_of_nonneg_left hprimitiveWeighted (Real.exp_pos (C * t)).le
    calc
      F t = Real.exp (C * t) * (Real.exp (-C * t) * F t) := by
        rw [← mul_assoc, show Real.exp (C * t) * Real.exp (-C * t) = 1 by
          rw [← Real.exp_add]
          rw [show C * t + -C * t = 0 by ring]
          simp]
        simp
      _ ≤ Real.exp (C * t) * ∫ x in 0..t, w x * g x := hmul
  -- Push the factor `exp (C * t)` under the integral and combine exponents.
  calc
    ∫ s in 0..t, f s = F t := rfl
    _ ≤ Real.exp (C * t) * ∫ x in 0..t, w x * g x := hscaled
    _ = ∫ x in 0..t, Real.exp (C * (t - x)) * g x := by
          calc
            Real.exp (C * t) * ∫ x in 0..t, w x * g x
                = ∫ x in 0..t, Real.exp (C * t) * (w x * g x) := by
                    symm
                    rw [intervalIntegral.integral_const_mul]
            _ = ∫ x in 0..t, Real.exp (C * (t - x)) * g x := by
                  apply intervalIntegral.integral_congr_ae
                  filter_upwards with x _
                  dsimp [w]
                  rw [← mul_assoc, ← Real.exp_add]
                  rw [show C * t + -C * x = C * (t - x) by ring]

/-- The integral of the exponential kernel against a constant `G` on `0..t` equals
`G * (exp (C * t) - 1) / C` for `t ≥ 0` and `C > 0`. -/
private lemma integral_exp_kernel_mul_const {C G t : ℝ} (ht : 0 ≤ t) (hC : 0 < C) :
    ∫ s in 0..t, Real.exp (C * (t - s)) * G = G * (Real.exp (C * t) - 1) / C := by
  let H := fun s ↦ -(G / C) * Real.exp (C * (t - s))
  have hkernelCont : Continuous fun s ↦ Real.exp (C * (t - s)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have hcont : ContinuousOn H (Icc 0 t) :=
    (continuous_const.mul hkernelCont).continuousOn
  have hint : IntervalIntegrable (fun s ↦ Real.exp (C * (t - s)) * G) volume 0 t :=
    (hkernelCont.mul continuous_const).intervalIntegrable 0 t
  have hderiv :
      ∀ s ∈ Ioo 0 t, HasDerivAt H (Real.exp (C * (t - s)) * G) s := by
    intro s _
    have heq : -(G / C) * (-C * Real.exp (C * (t - s))) =
        Real.exp (C * (t - s)) * G := by
      field_simp [hC.ne']
    rw [← heq]
    exact (hasDerivAt_exp_kernel C t s).const_mul (-(G / C))
  -- Use an explicit antiderivative of the kernel.
  calc
    ∫ s in 0..t, Real.exp (C * (t - s)) * G = H t - H 0 := by
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hcont hderiv hint
    _ = G * (Real.exp (C * t) - 1) / C := by
          dsimp [H]
          simp
          field_simp [hC.ne']
          ring

-- Proof sketch: define `F t = ∫ s in 0..t, f s` and differentiate
-- `t ↦ Real.exp (-C * t) * F t`. The hypothesis gives
-- `(Real.exp (-C * t) * F t)' ≤ Real.exp (-C * t) * g t`; integrate this differential inequality
-- from `0` to `t`, then substitute the resulting bound for `F t` back into the original estimate.
/-- For `T ≥ 0` and `C > 0`, suppose `f` and `g` are interval integrable on `0..T` and
`f` is bounded above pointwise on `[0,T]` by `g` plus `C` times its primitive. Then `f`
is bounded above there by `g` plus `C` times the exponential convolution with `g`. -/
theorem gronwall_le
    {f g : ℝ → ℝ} {T C : ℝ}
    (hT : 0 ≤ T) (hC : 0 < C)
    (hf : IntervalIntegrable f volume 0 T)
    (hg : IntervalIntegrable g volume 0 T)
    (hfg : ∀ t ∈ Icc 0 T, f t ≤ g t + C * (∫ s in 0..t, f s)) :
    ∀ t ∈ Icc 0 T, f t ≤ g t + C * (∫ s in 0..t, Real.exp (C * (t - s)) * g s) := by
  intro t ht
  have hprimitive :=
    gronwall_primitive_le hT hC hf hg hfg t ht
  -- Substitute the primitive bound back into the original pointwise inequality.
  have hscaled :
      C * (∫ s in 0..t, f s) ≤ C * (∫ s in 0..t, Real.exp (C * (t - s)) * g s) :=
    mul_le_mul_of_nonneg_left hprimitive hC.le
  nlinarith [hfg t ht, hscaled]

-- Proof sketch: apply `gronwall_le` with the constant function `g(t) = G`, then
-- compute the resulting exponential convolution explicitly to obtain `G * Real.exp (C * t)`.
/-- For `T ≥ 0` and `C > 0`, an interval-integrable function `f` bounded above on `[0,T]`
by a constant `G` plus `C` times its primitive satisfies `f t ≤ G * exp (C * t)` there. -/
theorem gronwall_le_const
    {f : ℝ → ℝ} {T C G : ℝ}
    (hT : 0 ≤ T) (hC : 0 < C)
    (hf : IntervalIntegrable f volume 0 T)
    (hfg : ∀ t ∈ Icc 0 T, f t ≤ G + C * (∫ s in 0..t, f s)) :
    ∀ t ∈ Icc 0 T, f t ≤ G * Real.exp (C * t) := by
  intro t ht
  have hconst : IntervalIntegrable (fun _ : ℝ ↦ G) volume 0 T := _root_.intervalIntegrable_const
  have hmain :=
    gronwall_le hT hC hf hconst
      (fun t ht ↦ by simpa using hfg t ht) t ht
  -- Rewrite the constant convolution explicitly and simplify the resulting algebra.
  calc
    f t ≤ G + C * (∫ s in 0..t, Real.exp (C * (t - s)) * G) := by
      simpa using hmain
    _ = G + C * (G * (Real.exp (C * t) - 1) / C) := by
      rw [integral_exp_kernel_mul_const ht.1 hC]
    _ = G * Real.exp (C * t) := by
      field_simp [hC.ne']
      ring

end ODE

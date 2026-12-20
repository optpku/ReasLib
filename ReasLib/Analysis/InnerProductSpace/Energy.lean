/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import ReasLib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Energy identities for curves in real inner product spaces
-/

public section

open MeasureTheory Set

namespace intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {a b : ℝ} {u v : ℝ → E}

theorem integral_two_mul_inner_deriv (hab : a ≤ b) (hv : ContinuousOn v (Icc a b))
    (hu : ∀ t ∈ Icc a b, HasDerivAt u (v t) t) :
    (∫ t in a..b, 2 * inner ℝ (u t) (v t)) = ‖u b‖ ^ 2 - ‖u a‖ ^ 2 := by
  have hc : ContinuousOn u (Icc a b) := fun t ht => (hu t ht).continuousAt.continuousWithinAt
  exact integral_eq_sub_of_hasDerivAt_of_le hab (hc.norm.pow 2)
    (fun t ht => (hu t (Ioo_subset_Icc_self ht)).norm_sq)
    ((continuousOn_const.mul (hc.inner hv)).intervalIntegrable_of_Icc hab)

/-- Exact energy balance for the equation with forcing term v + c • u,
where v is the derivative of u. The initial value and the sign of c are arbitrary. -/
theorem integral_norm_sq_add_smul (hab : a ≤ b) (hv : ContinuousOn v (Icc a b))
    (hu : ∀ t ∈ Icc a b, HasDerivAt u (v t) t) (c : ℝ) :
    (∫ t in a..b, ‖v t + c • u t‖ ^ 2) = (∫ t in a..b, ‖v t‖ ^ 2) +
      (∫ t in a..b, ‖c • u t‖ ^ 2) + c * (‖u b‖ ^ 2 - ‖u a‖ ^ 2) := by
  have hc : ContinuousOn u (Icc a b) := fun t ht => (hu t ht).continuousAt.continuousWithinAt
  have h₁ : IntervalIntegrable (fun t => ‖v t‖ ^ 2) volume a b :=
     (hv.norm.pow 2).intervalIntegrable_of_Icc (μ := volume) hab
  have h₂ : IntervalIntegrable (fun t => ‖c • u t‖ ^ 2) volume a b :=
     ((continuousOn_const.smul hc : ContinuousOn (fun t => c • u t) _).norm.pow
    2).intervalIntegrable_of_Icc (μ := volume) hab
  have h₃ : IntervalIntegrable (fun t => 2 * inner ℝ (u t) (v t)) volume a b :=
    (continuousOn_const.mul (hc.inner hv)).intervalIntegrable_of_Icc hab
  rw [← integral_two_mul_inner_deriv hab hv hu, ← integral_const_mul, ← integral_add h₁ h₂,
    ← integral_add (h₁.add h₂) (h₃.const_mul c)]
  refine integral_congr fun t _ => ?_
  rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm (v t)]
  ring

end intervalIntegral

/-- The same identity with a derivative prescribed only almost everywhere.
Absolute continuity is required for the curve, with no orientation assumption. -/
theorem AbsolutelyContinuousOnInterval.integral_two_mul_inner_deriv
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a b : ℝ} {u v : ℝ → E} (hu : AbsolutelyContinuousOnInterval u a b)
    (hv : ∀ᵐ t ∂volume.restrict (uIcc a b), HasDerivAt u (v t) t) :
    (∫ t in a..b, 2 * inner ℝ (u t) (v t)) = ‖u b‖ ^ 2 - ‖u a‖ ^ 2 := by
  refine Eq.trans ?_ hu.norm_sq.integral_deriv_eq_sub
  apply intervalIntegral.integral_congr_ae_restrict
  filter_upwards [hv.filter_mono
    (ae_mono (Measure.restrict_mono uIoc_subset_uIcc le_rfl))] with t ht
  exact ht.norm_sq.deriv.symm

/-- Energy identity for an indefinite integral, with no condition on the order of
the two endpoints. A pointwise primitive on the interval is sufficient. -/
theorem IntervalIntegrable.norm_sq_sub_eq_integral_of_sub_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {a b : ℝ} {u v : ℝ → E} (hv : IntervalIntegrable v volume a b)
    (hu : ∀ t ∈ uIcc a b, u t - u a = ∫ s in a..t, v s) :
    ‖u b‖ ^ 2 - ‖u a‖ ^ 2 = ∫ s in a..b, 2 * inner ℝ (u s) (v s) := by
  let f := (fun _ : ℝ => u a) + (fun t => ∫ s in a..t, v s)
  have he (t) (ht : t ∈ uIcc a b) : u t = f t := sub_eq_iff_eq_add'.mp (hu t ht)
  have ha : AbsolutelyContinuousOnInterval (fun _ : ℝ => u a) a b :=
    (LipschitzWith.const (u a)).lipschitzOnWith.absolutelyContinuousOnInterval
  have hf : AbsolutelyContinuousOnInterval f a b :=
    ha.add (hv.absolutelyContinuousOnInterval_integral left_mem_uIcc)
  have hd : ∀ᵐ t ∂volume.restrict (uIcc a b), HasDerivAt f (v t) t := by
    rw [ae_restrict_iff' measurableSet_uIcc]
    filter_upwards [hv.ae_hasDerivAt_integral] with t ht hmem
    simpa only [zero_add] using (hasDerivAt_const t (u a)).add (ht hmem a left_mem_uIcc)
  rw [he b right_mem_uIcc, he a left_mem_uIcc, ← hf.integral_two_mul_inner_deriv hd]
  exact intervalIntegral.integral_congr fun t ht => by rw [he t ht]

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Fredholm integral operators on real L²

A square-integrable kernel on the product space induces a unique bounded operator
on real L² whose value is given almost everywhere by integrating the kernel against
the input. Its operator norm is bounded by the square root of the integral of the
squared kernel.

For sigma-finite measures the adjoint is the operator with the two kernel variables
exchanged. Thus an almost everywhere symmetric kernel induces a self-adjoint operator.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 2.
-/

public section

open scoped ENNReal

noncomputable section

namespace RealL2

variable {Ω : Type} [MeasurableSpace Ω]
variable (μ : MeasureTheory.Measure Ω)
variable (k : Ω → Ω → ℝ)

/-- The pointwise Fredholm first-kind integral transform associated to the kernel `k`. -/
@[expose]
def kernelFunction (f : MeasureTheory.Lp ℝ 2 μ) : Ω → ℝ :=
  fun x ↦ ∫ y, k x y * f y ∂μ

/-- Pointwise formula for `kernelFunction`. -/
theorem kernelFunction_apply (f : MeasureTheory.Lp ℝ 2 μ) (x : Ω) :
    kernelFunction μ k f x = ∫ y, k x y * f y ∂μ :=
  rfl

/-- A bounded operator on real `L²(Ω)` realizes the Fredholm kernel `k` when it agrees almost
everywhere with the pointwise integral transform on every input. -/
@[expose]
def IsKernelOperator
    (K : MeasureTheory.Lp ℝ 2 μ →L[ℝ] MeasureTheory.Lp ℝ 2 μ) : Prop :=
  ∀ f : MeasureTheory.Lp ℝ 2 μ, K f =ᵐ[μ] kernelFunction μ k f

/-- The defining almost-everywhere formula of a Fredholm kernel operator realization. -/
theorem IsKernelOperator.ae_eq_kernelFunction
    {K : MeasureTheory.Lp ℝ 2 μ →L[ℝ] MeasureTheory.Lp ℝ 2 μ}
    (hK : IsKernelOperator μ k K) (f : MeasureTheory.Lp ℝ 2 μ) :
    K f =ᵐ[μ] kernelFunction μ k f :=
  hK f

/-- A Fredholm kernel operator realization is unique. -/
theorem kernelOperator_ext
    {K K' : MeasureTheory.Lp ℝ 2 μ →L[ℝ] MeasureTheory.Lp ℝ 2 μ}
    (hK : IsKernelOperator μ k K) (hK' : IsKernelOperator μ k K') :
    K = K' := by
  -- Two realizations coincide because they agree a.e. with the same kernel formula on every input.
  ext f
  exact (hK f).trans (hK' f).symm

section

variable [MeasureTheory.SFinite μ]

/-- An `L²(μ × μ)` kernel has `L²(μ)` sections in the second variable for
almost every first coordinate. -/
theorem kernelSection_memLp_ae
    (h_kernel :
      MeasureTheory.MemLp (fun z : Ω × Ω ↦ k z.1 z.2) 2
        (MeasureTheory.Measure.prod μ μ)) :
    ∀ᵐ x ∂μ, MeasureTheory.MemLp (fun y ↦ k x y) 2 μ := by
  -- Rewrite the product `L²` hypothesis as integrability of the squared kernel on `Ω × Ω`.
  have hk_sq : MeasureTheory.Integrable (fun z : Ω × Ω ↦ (k z.1 z.2) ^ (2 : ℕ))
      (MeasureTheory.Measure.prod μ μ) := by
    rw [MeasureTheory.memLp_two_iff_integrable_sq h_kernel.aestronglyMeasurable] at h_kernel
    exact h_kernel
  -- Fubini gives square-integrable sections for almost every first coordinate.
  have h_section_sq : ∀ᵐ x ∂μ, MeasureTheory.Integrable (fun y ↦ (k x y) ^ (2 : ℕ)) μ := by
    simpa using MeasureTheory.Integrable.prod_right_ae hk_sq
  -- The product `AEStronglyMeasurable` hypothesis also descends to almost every section.
  have h_section_ae : ∀ᵐ x ∂μ, MeasureTheory.AEStronglyMeasurable (fun y ↦ k x y) μ := by
    simpa using MeasureTheory.AEStronglyMeasurable.prodMk_left (μ := μ) (ν := μ)
      h_kernel.aestronglyMeasurable
  filter_upwards [h_section_sq, h_section_ae] with x hx_sq hx_ae
  rw [MeasureTheory.memLp_two_iff_integrable_sq hx_ae]
  exact hx_sq

/-- Almost every section satisfies the pointwise `L²` Cauchy-Schwarz bound
for the Fredholm transform. -/
theorem kernelFunction_sq_le_ae
    (h_kernel :
      MeasureTheory.MemLp (fun z : Ω × Ω ↦ k z.1 z.2) 2
        (MeasureTheory.Measure.prod μ μ))
    (f : MeasureTheory.Lp ℝ 2 μ) :
    ∀ᵐ x ∂μ,
      (kernelFunction μ k f x) ^ (2 : ℕ) ≤
        ‖f‖ ^ (2 : ℕ) * ∫ y, (k x y) ^ (2 : ℕ) ∂μ := by
  -- For almost every `x`, package the section `y ↦ k x y` as an `L²` vector and compare with `f`.
  filter_upwards [kernelSection_memLp_ae (μ := μ) (k := k) h_kernel] with x hx
  let sx : MeasureTheory.Lp ℝ 2 μ := hx.toLp (fun y ↦ k x y)
  have hsx_ae : sx =ᵐ[μ] fun y ↦ k x y := hx.coeFn_toLp
  have h_inner_eq : inner ℝ sx f = kernelFunction μ k f x := by
    calc
      inner ℝ sx f = ∫ y, sx y * f y ∂μ := by
        rw [MeasureTheory.L2.inner_def]
        apply MeasureTheory.integral_congr_ae
        filter_upwards with y
        simp [mul_comm]
      _ = ∫ y, k x y * f y ∂μ := by
        apply MeasureTheory.integral_congr_ae
        filter_upwards [hsx_ae] with y hy
        simp [hy]
      _ = kernelFunction μ k f x := by
        rw [kernelFunction_apply]
  have h_abs :
      |kernelFunction μ k f x| ≤ ‖sx‖ * ‖f‖ := by
    calc
      |kernelFunction μ k f x| = |inner ℝ sx f| := by rw [← h_inner_eq]
      _ ≤ ‖sx‖ * ‖f‖ := by
        simpa [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) sx f
  have hsx_norm_sq :
      ‖sx‖ ^ (2 : ℕ) = ∫ y, (k x y) ^ (2 : ℕ) ∂μ := by
    calc
      ‖sx‖ ^ (2 : ℕ) = inner ℝ sx sx := by
        exact (real_inner_self_eq_norm_sq sx).symm
      _ = ∫ y, sx y * sx y ∂μ := by
        rw [MeasureTheory.L2.inner_def]
        apply MeasureTheory.integral_congr_ae
        filter_upwards with y
        simp [pow_two]
      _ = ∫ y, (sx y) ^ (2 : ℕ) ∂μ := by
        apply MeasureTheory.integral_congr_ae
        filter_upwards with y
        symm
        rw [pow_two]
      _ = ∫ y, (k x y) ^ (2 : ℕ) ∂μ := by
        apply MeasureTheory.integral_congr_ae
        filter_upwards [hsx_ae] with y hy
        simp [hy]
  have h_sq_abs :
      |kernelFunction μ k f x| ^ (2 : ℕ) ≤ (‖sx‖ * ‖f‖) ^ (2 : ℕ) := by
    exact sq_le_sq.mpr (by
      simpa [abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] using h_abs)
  -- Replace the section norm by its integral formula to get the stated kernel-energy bound.
  calc
    (kernelFunction μ k f x) ^ (2 : ℕ) = |kernelFunction μ k f x| ^ (2 : ℕ) := by
      rw [sq_abs]
    _ ≤ (‖sx‖ * ‖f‖) ^ (2 : ℕ) := h_sq_abs
    _ = ‖sx‖ ^ (2 : ℕ) * ‖f‖ ^ (2 : ℕ) := by rw [mul_pow]
    _ = ‖f‖ ^ (2 : ℕ) * ∫ y, (k x y) ^ (2 : ℕ) ∂μ := by
      rw [hsx_norm_sq, mul_comm]

/-- A square-integrable Fredholm kernel maps real `L²(Ω)` back into `L²(Ω)`. -/
theorem kernelFunction_memLp
    (h_kernel :
      MeasureTheory.MemLp (fun z : Ω × Ω ↦ k z.1 z.2) 2
        (MeasureTheory.Measure.prod μ μ))
    (f : MeasureTheory.Lp ℝ 2 μ) :
    MeasureTheory.MemLp (kernelFunction μ k f) 2 μ := by
  -- The product kernel and the second-coordinate copy of `f` make the pointwise integral
  -- transform a.e.-strongly measurable in the first coordinate.
  have h_integrand_ae :
      MeasureTheory.AEStronglyMeasurable
        (fun z : Ω × Ω ↦ k z.1 z.2 * f z.2) (MeasureTheory.Measure.prod μ μ) := by
    exact h_kernel.aestronglyMeasurable.mul (MeasureTheory.Lp.aestronglyMeasurable f).comp_snd
  have h_kernelFunction_ae :
      MeasureTheory.AEStronglyMeasurable (kernelFunction μ k f) μ := by
    change MeasureTheory.AEStronglyMeasurable (fun x ↦ ∫ y, k x y * f y ∂μ) μ
    simpa using
      MeasureTheory.AEStronglyMeasurable.integral_prod_right' (μ := μ) (ν := μ) h_integrand_ae
  -- Integrating the squared-kernel sections gives the integrable majorant from the pointwise bound.
  have hk_sq : MeasureTheory.Integrable (fun z : Ω × Ω ↦ (k z.1 z.2) ^ (2 : ℕ))
      (MeasureTheory.Measure.prod μ μ) := by
    exact h_kernel.integrable_sq
  have h_section_energy :
      MeasureTheory.Integrable (fun x ↦ ∫ y, (k x y) ^ (2 : ℕ) ∂μ) μ := by
    simpa using MeasureTheory.Integrable.integral_prod_left hk_sq
  have h_majorant :
      MeasureTheory.Integrable
        (fun x ↦ ‖f‖ ^ (2 : ℕ) * ∫ y, (k x y) ^ (2 : ℕ) ∂μ) μ := by
    exact h_section_energy.const_mul (‖f‖ ^ (2 : ℕ))
  -- The sectionwise Cauchy-Schwarz estimate upgrades the pointwise transform to an `L²` function.
  rw [MeasureTheory.memLp_two_iff_integrable_sq h_kernelFunction_ae]
  refine MeasureTheory.Integrable.mono_nonneg h_majorant (h_kernelFunction_ae.pow 2) ?_ ?_
  · exact Filter.Eventually.of_forall fun x ↦ sq_nonneg _
  · exact kernelFunction_sq_le_ae (μ := μ) (k := k) h_kernel f

/-- The raw Fredholm transform is almost everywhere additive in the
input `L²` datum. -/
theorem kernelFunction_add_ae
    (h_kernel :
      MeasureTheory.MemLp (fun z : Ω × Ω ↦ k z.1 z.2) 2
        (MeasureTheory.Measure.prod μ μ))
    (f g : MeasureTheory.Lp ℝ 2 μ) :
    kernelFunction μ k (f + g) =ᵐ[μ]
      fun x ↦ kernelFunction μ k f x + kernelFunction μ k g x := by
  -- For almost every section, `integral_add` turns the raw kernel integral into the sum of the
  -- two sectionwise integrals.
  filter_upwards [kernelSection_memLp_ae (μ := μ) (k := k) h_kernel] with x hx
  have hf_int : MeasureTheory.Integrable (fun y ↦ k x y * f y) μ :=
    hx.integrable_mul (MeasureTheory.Lp.memLp f)
  have hg_int : MeasureTheory.Integrable (fun y ↦ k x y * g y) μ :=
    hx.integrable_mul (MeasureTheory.Lp.memLp g)
  have hfg_int : MeasureTheory.Integrable (fun y ↦ k x y * (f + g) y) μ :=
    hx.integrable_mul (MeasureTheory.Lp.memLp (f + g))
  have h_integrand :
      (fun y ↦ k x y * (f + g) y) =ᵐ[μ]
        fun y ↦ k x y * f y + k x y * g y := by
    filter_upwards [MeasureTheory.Lp.coeFn_add f g] with y hy
    simpa [Pi.add_apply, mul_add] using congrArg (fun t : ℝ ↦ k x y * t) hy
  calc
    kernelFunction μ k (f + g) x = ∫ y, k x y * (f + g) y ∂μ := by
      rfl
    _ = ∫ y, (k x y * f y + k x y * g y) ∂μ := by
      exact MeasureTheory.integral_congr_ae h_integrand
    _ = ∫ y, k x y * f y ∂μ + ∫ y, k x y * g y ∂μ := by
      exact MeasureTheory.integral_add hf_int hg_int
    _ = kernelFunction μ k f x + kernelFunction μ k g x := by
      rfl

/-- The raw Fredholm transform is almost everywhere scalar-linear in the
input `L²` datum. -/
theorem kernelFunction_smul_ae
    (h_kernel :
      MeasureTheory.MemLp (fun z : Ω × Ω ↦ k z.1 z.2) 2
        (MeasureTheory.Measure.prod μ μ))
    (c : ℝ) (f : MeasureTheory.Lp ℝ 2 μ) :
    kernelFunction μ k (c • f) =ᵐ[μ] fun x ↦ c * kernelFunction μ k f x := by
  -- For almost every section, `integral_smul` moves the scalar outside the raw kernel integral.
  filter_upwards [kernelSection_memLp_ae (μ := μ) (k := k) h_kernel] with x hx
  have hf_int : MeasureTheory.Integrable (fun y ↦ k x y * f y) μ :=
    hx.integrable_mul (MeasureTheory.Lp.memLp f)
  have hcf_int : MeasureTheory.Integrable (fun y ↦ k x y * (c • f) y) μ :=
    hx.integrable_mul (MeasureTheory.Lp.memLp (c • f))
  have h_integrand :
      (fun y ↦ k x y * (c • f) y) =ᵐ[μ] fun y ↦ c * (k x y * f y) := by
    filter_upwards [MeasureTheory.Lp.coeFn_smul c f] with y hy
    simpa [Pi.smul_apply, mul_assoc, mul_left_comm] using congrArg (fun t : ℝ ↦ k x y * t) hy
  calc
    kernelFunction μ k (c • f) x = ∫ y, k x y * (c • f) y ∂μ := by
      rfl
    _ = ∫ y, c * (k x y * f y) ∂μ := by
      exact MeasureTheory.integral_congr_ae h_integrand
    _ = c * ∫ y, k x y * f y ∂μ := by
      simpa using MeasureTheory.integral_const_mul c (fun y ↦ k x y * f y)
    _ = c * kernelFunction μ k f x := by
      rfl

/-- The `toLp`-packaged Fredholm output is additive in the input datum. -/
private theorem kernelFunction_toLp_add
    (h_kernel :
      MeasureTheory.MemLp (fun z : Ω × Ω ↦ k z.1 z.2) 2
        (MeasureTheory.Measure.prod μ μ))
    (f g : MeasureTheory.Lp ℝ 2 μ) :
    (kernelFunction_memLp μ k h_kernel (f + g)).toLp (kernelFunction μ k (f + g)) =
      (kernelFunction_memLp μ k h_kernel f).toLp (kernelFunction μ k f) +
        (kernelFunction_memLp μ k h_kernel g).toLp (kernelFunction μ k g) := by
  -- Transport the a.e. additive raw formula through the quotient map into `L²(Ω)`.
  rw [← MeasureTheory.MemLp.toLp_add
    (hf := kernelFunction_memLp μ k h_kernel f)
    (hg := kernelFunction_memLp μ k h_kernel g)]
  exact MeasureTheory.MemLp.toLp_congr
    (kernelFunction_memLp μ k h_kernel (f + g))
    ((kernelFunction_memLp μ k h_kernel f).add (kernelFunction_memLp μ k h_kernel g))
    (kernelFunction_add_ae (μ := μ) (k := k) h_kernel f g)

/-- The `toLp`-packaged Fredholm output is scalar-linear in the input
datum. -/
private theorem kernelFunction_toLp_smul
    (h_kernel :
      MeasureTheory.MemLp (fun z : Ω × Ω ↦ k z.1 z.2) 2
        (MeasureTheory.Measure.prod μ μ))
    (c : ℝ) (f : MeasureTheory.Lp ℝ 2 μ) :
    (kernelFunction_memLp μ k h_kernel (c • f)).toLp (kernelFunction μ k (c • f)) =
      c • (kernelFunction_memLp μ k h_kernel f).toLp (kernelFunction μ k f) := by
  -- Transport the a.e. scalar-linearity of the raw formula through `MemLp.toLp`.
  rw [← MeasureTheory.MemLp.toLp_const_smul c
    (hf := kernelFunction_memLp μ k h_kernel f)]
  exact MeasureTheory.MemLp.toLp_congr
    (kernelFunction_memLp μ k h_kernel (c • f))
    ((kernelFunction_memLp μ k h_kernel f).const_smul c)
    (kernelFunction_smul_ae (μ := μ) (k := k) h_kernel c f)

/-- The canonical `L²` Fredholm output obeys the expected operator-norm
bound. -/
private theorem kernelFunction_toLp_norm_le
    (h_kernel :
      MeasureTheory.MemLp (fun z : Ω × Ω ↦ k z.1 z.2) 2
        (MeasureTheory.Measure.prod μ μ))
    (f : MeasureTheory.Lp ℝ 2 μ) :
    ‖(kernelFunction_memLp μ k h_kernel f).toLp (kernelFunction μ k f)‖ ≤
      Real.sqrt
          (∫ z : Ω × Ω, (k z.1 z.2) ^ (2 : ℕ) ∂(MeasureTheory.Measure.prod μ μ)) * ‖f‖ := by
  -- Package the raw integral transform as an `L²` vector and compare its squared norm with the
  -- integrated sectionwise Cauchy-Schwarz bound.
  let Tf : MeasureTheory.Lp ℝ 2 μ :=
    (kernelFunction_memLp μ k h_kernel f).toLp (kernelFunction μ k f)
  let energy : ℝ :=
    ∫ z : Ω × Ω, (k z.1 z.2) ^ (2 : ℕ) ∂(MeasureTheory.Measure.prod μ μ)
  have hk_sq : MeasureTheory.Integrable (fun z : Ω × Ω ↦ (k z.1 z.2) ^ (2 : ℕ))
      (MeasureTheory.Measure.prod μ μ) := by
    exact h_kernel.integrable_sq
  have hTf_sq_int : MeasureTheory.Integrable (fun x ↦ (Tf x) ^ (2 : ℕ)) μ := by
    have hTf_memLp : MeasureTheory.MemLp (fun x ↦ Tf x) 2 μ := MeasureTheory.Lp.memLp Tf
    rw [MeasureTheory.memLp_two_iff_integrable_sq (MeasureTheory.Lp.aestronglyMeasurable Tf)]
      at hTf_memLp
    exact hTf_memLp
  have h_section_energy : MeasureTheory.Integrable (fun x ↦ ∫ y, (k x y) ^ (2 : ℕ) ∂μ) μ := by
    simpa using MeasureTheory.Integrable.integral_prod_left hk_sq
  have h_majorant :
      MeasureTheory.Integrable
        (fun x ↦ ‖f‖ ^ (2 : ℕ) * ∫ y, (k x y) ^ (2 : ℕ) ∂μ) μ := by
    exact h_section_energy.const_mul (‖f‖ ^ (2 : ℕ))
  have hpoint :
      ∀ᵐ x ∂μ, (Tf x) ^ (2 : ℕ) ≤ ‖f‖ ^ (2 : ℕ) * ∫ y, (k x y) ^ (2 : ℕ) ∂μ := by
    filter_upwards
      [MeasureTheory.MemLp.coeFn_toLp (kernelFunction_memLp μ k h_kernel f),
        kernelFunction_sq_le_ae (μ := μ) (k := k) h_kernel f] with x hTf hx
    simpa [Tf, hTf] using hx
  have h_integral_le :
      ∫ x, (Tf x) ^ (2 : ℕ) ∂μ ≤
        ∫ x, ‖f‖ ^ (2 : ℕ) * ∫ y, (k x y) ^ (2 : ℕ) ∂μ ∂μ := by
    exact MeasureTheory.integral_mono_ae hTf_sq_int h_majorant hpoint
  have hTf_norm_sq : ‖Tf‖ ^ (2 : ℕ) = ∫ x, (Tf x) ^ (2 : ℕ) ∂μ := by
    calc
      ‖Tf‖ ^ (2 : ℕ) = inner ℝ Tf Tf := by
        exact (real_inner_self_eq_norm_sq Tf).symm
      _ = ∫ x, inner ℝ (Tf x) (Tf x) ∂μ := by
        rw [MeasureTheory.L2.inner_def]
      _ = ∫ x, (Tf x) ^ (2 : ℕ) ∂μ := by
        apply MeasureTheory.integral_congr_ae
        filter_upwards with x
        simp [Real.norm_eq_abs, sq_abs]
  have h_energy_nonneg : 0 ≤ energy := by
    dsimp [energy]
    exact MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
  have hsq :
      ‖Tf‖ ^ (2 : ℕ) ≤ energy * ‖f‖ ^ (2 : ℕ) := by
    calc
      ‖Tf‖ ^ (2 : ℕ) = ∫ x, (Tf x) ^ (2 : ℕ) ∂μ := hTf_norm_sq
      _ ≤ ∫ x, ‖f‖ ^ (2 : ℕ) * ∫ y, (k x y) ^ (2 : ℕ) ∂μ ∂μ := h_integral_le
      _ = ‖f‖ ^ (2 : ℕ) * energy := by
        rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_integral hk_sq]
      _ = energy * ‖f‖ ^ (2 : ℕ) := by ring
  have hsq_target :
      ‖Tf‖ ^ (2 : ℕ) ≤ (Real.sqrt energy * ‖f‖) ^ (2 : ℕ) := by
    simpa [energy, mul_pow, Real.sq_sqrt h_energy_nonneg] using hsq
  have hTf_nonneg : 0 ≤ ‖Tf‖ := norm_nonneg _
  have htarget_nonneg : 0 ≤ Real.sqrt energy * ‖f‖ := by
    exact mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hfinal : ‖Tf‖ ≤ Real.sqrt energy * ‖f‖ := by
    nlinarith
  simpa [Tf, energy] using hfinal

/-- The raw `toLp` Fredholm transform defines a linear map on `L²(Ω)`. -/
def kernelLinearMap
    (h_kernel :
      MeasureTheory.MemLp (fun z : Ω × Ω ↦ k z.1 z.2) 2
        (MeasureTheory.Measure.prod μ μ)) :
    MeasureTheory.Lp ℝ 2 μ →ₗ[ℝ] MeasureTheory.Lp ℝ 2 μ where
  toFun := fun f ↦ (kernelFunction_memLp μ k h_kernel f).toLp (kernelFunction μ k f)
  map_add' := kernelFunction_toLp_add (μ := μ) (k := k) h_kernel
  map_smul' := kernelFunction_toLp_smul (μ := μ) (k := k) h_kernel

/-- The canonical `L²` Fredholm realization obtained from
`kernelFunction_memLp`. -/
def kernelOperator
    (h_kernel :
      MeasureTheory.MemLp (fun z : Ω × Ω ↦ k z.1 z.2) 2
        (MeasureTheory.Measure.prod μ μ)) :
    MeasureTheory.Lp ℝ 2 μ →L[ℝ] MeasureTheory.Lp ℝ 2 μ :=
  (kernelLinearMap μ k h_kernel).mkContinuous
    (Real.sqrt
      (∫ z : Ω × Ω, (k z.1 z.2) ^ (2 : ℕ) ∂(MeasureTheory.Measure.prod μ μ)))
    (kernelFunction_toLp_norm_le (μ := μ) (k := k) h_kernel)

/-- The canonical `toLp` realization satisfies the Fredholm kernel formula
almost everywhere. -/
theorem kernelOperator_isKernelOperator
    (h_kernel :
      MeasureTheory.MemLp (fun z : Ω × Ω ↦ k z.1 z.2) 2
        (MeasureTheory.Measure.prod μ μ)) :
    IsKernelOperator μ k (kernelOperator μ k h_kernel) := by
  -- The canonical realization is represented by the same raw kernel integral function.
  intro f
  simpa [kernelOperator, kernelLinearMap] using
    (MeasureTheory.MemLp.coeFn_toLp (kernelFunction_memLp μ k h_kernel f))

/-- The canonical `toLp` realization inherits the explicit operator-norm
bound from the `mkContinuous` constructor. -/
theorem norm_kernelOperator_le
    (h_kernel :
      MeasureTheory.MemLp (fun z : Ω × Ω ↦ k z.1 z.2) 2
        (MeasureTheory.Measure.prod μ μ)) :
    ‖kernelOperator μ k h_kernel‖ ≤
      Real.sqrt
        (∫ z : Ω × Ω, (k z.1 z.2) ^ (2 : ℕ) ∂(MeasureTheory.Measure.prod μ μ)) := by
  -- The continuous linear realization uses exactly the proven `toLp` operator estimate.
  exact LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) <|
    kernelFunction_toLp_norm_le (μ := μ) (k := k) h_kernel

/-- A square-integrable kernel on `Ω × Ω` determines a unique bounded operator on real `L²(Ω)`
with the Fredholm integral formula. -/
theorem existsUnique_kernelOperator
    (h_kernel :
      MeasureTheory.MemLp (fun z : Ω × Ω ↦ k z.1 z.2) 2
        (MeasureTheory.Measure.prod μ μ)) :
    ∃! K : MeasureTheory.Lp ℝ 2 μ →L[ℝ] MeasureTheory.Lp ℝ 2 μ,
      IsKernelOperator μ k K := by
  -- Build the canonical `MemLp.toLp` realization first, then uniqueness is
  -- exactly `kernelOperator_ext`.
  refine ⟨kernelOperator μ k h_kernel, kernelOperator_isKernelOperator
    (μ := μ) (k := k) h_kernel, ?_⟩
  intro K hK
  exact kernelOperator_ext (μ := μ) (k := k) hK
    (kernelOperator_isKernelOperator (μ := μ) (k := k) h_kernel)

/-- Any Fredholm kernel operator realization has norm bounded by the square root of the kernel
energy on `Ω × Ω`. -/
theorem kernelOperator_norm_le
    (h_kernel :
      MeasureTheory.MemLp (fun z : Ω × Ω ↦ k z.1 z.2) 2
        (MeasureTheory.Measure.prod μ μ))
    {K : MeasureTheory.Lp ℝ 2 μ →L[ℝ] MeasureTheory.Lp ℝ 2 μ}
    (hK : IsKernelOperator μ k K) :
    ‖K‖ ≤
      Real.sqrt (∫ z : Ω × Ω, (k z.1 z.2) ^ (2 : ℕ) ∂(MeasureTheory.Measure.prod μ μ)) := by
  -- Compare `K` with the canonical realization and transfer the explicit norm bound.
  have h_eq :
      K = kernelOperator μ k h_kernel := by
    exact kernelOperator_ext (μ := μ) (k := k) hK
      (kernelOperator_isKernelOperator (μ := μ) (k := k) h_kernel)
  rw [h_eq]
  exact norm_kernelOperator_le (μ := μ) (k := k) h_kernel

end

/-- The square-integrable kernel with swapped variables also defines a Fredholm operator. -/
theorem kernel_swap_memLp [MeasureTheory.SFinite μ]
    (h_kernel :
      MeasureTheory.MemLp (fun z : Ω × Ω ↦ k z.1 z.2) 2
        (MeasureTheory.Measure.prod μ μ)) :
    MeasureTheory.MemLp (fun z : Ω × Ω ↦ k z.2 z.1) 2
      (MeasureTheory.Measure.prod μ μ) := by
  -- Swapping the variables preserves the product measure, so the `L²` norm is unchanged.
  convert
    (h_kernel.comp_measurePreserving
      (MeasureTheory.Measure.measurePreserving_swap (μ := μ) (ν := μ)) :
        MeasureTheory.MemLp (((fun z : Ω × Ω ↦ k z.1 z.2) ∘ Prod.swap)) 2
          (MeasureTheory.Measure.prod μ μ))
  rfl

/-- Pairing against a finite-measure indicator test identifies the
adjoint with the swapped canonical kernel realization. -/
private theorem indicatorConst_pairing_adjoint_eq_swap
    [MeasureTheory.SFinite μ]
    (h_kernel :
      MeasureTheory.MemLp (fun z : Ω × Ω ↦ k z.1 z.2) 2
        (MeasureTheory.Measure.prod μ μ))
    {K : MeasureTheory.Lp ℝ 2 μ →L[ℝ] MeasureTheory.Lp ℝ 2 μ}
    (hK : IsKernelOperator μ k K)
    (s : Set Ω) (hs : MeasurableSet s) (hμs : μ s < ∞) (c : ℝ)
    (f : MeasureTheory.Lp ℝ 2 μ) :
    inner ℝ (K f) (MeasureTheory.Lp.simpleFunc.indicatorConst 2 hs hμs.ne c) =
      inner ℝ f
        ((kernelOperator μ (fun x y ↦ k y x)
          (kernel_swap_memLp (μ := μ) (k := k) h_kernel))
          (MeasureTheory.Lp.simpleFunc.indicatorConst 2 hs hμs.ne c)) := by
  -- Package the swapped canonical realization once so the later rewrites stay stable.
  let g : MeasureTheory.Lp ℝ 2 μ := MeasureTheory.Lp.simpleFunc.indicatorConst 2 hs hμs.ne c
  let Kswap : MeasureTheory.Lp ℝ 2 μ →L[ℝ] MeasureTheory.Lp ℝ 2 μ :=
    kernelOperator μ (fun x y ↦ k y x) (kernel_swap_memLp (μ := μ) (k := k) h_kernel)
  have hg_ae : g =ᵐ[μ] s.indicator fun _ ↦ c := by
    simpa [g] using
      (MeasureTheory.indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (μ := μ)
        (hs := hs) (hμs := hμs.ne) (c := c))
  have hKswap :
      IsKernelOperator μ (fun x y ↦ k y x) Kswap :=
    kernelOperator_isKernelOperator (μ := μ) (k := fun x y ↦ k y x)
      (kernel_swap_memLp (μ := μ) (k := k) h_kernel)
  -- Restrict the first variable to the finite-measure set `s` so Fubini applies to the product
  -- integrand built from the kernel and the fixed `L²` datum `f`.
  have h_kernel_restrict :
      MeasureTheory.MemLp (fun z : Ω × Ω ↦ k z.1 z.2) 2 ((μ.restrict s).prod μ) := by
    convert (h_kernel.restrict (s ×ˢ Set.univ)) using 1
    rw [MeasureTheory.Measure.restrict_prod_eq_prod_univ]
  have hf_prod :
      MeasureTheory.MemLp (fun z : Ω × Ω ↦ f z.2) 2 ((μ.restrict s).prod μ) := by
    exact @MeasureTheory.MemLp.comp_snd Ω Ω ℝ _ _ _ _ μ 2 _
      (MeasureTheory.Lp.memLp f) (μ.restrict s)
      (MeasureTheory.isFiniteMeasure_restrict.2 hμs.ne) inferInstance
  have h_fubini :
      MeasureTheory.Integrable (fun z : Ω × Ω ↦ k z.1 z.2 * f z.2 * c)
        ((μ.restrict s).prod μ) := by
    exact (h_kernel_restrict.integrable_mul hf_prod).mul_const c
  -- Rewrite the left pairing as an iterated integral over the restricted first measure.
  have h_left :
      inner ℝ (K f) g = ∫ x in s, ∫ y, k x y * f y * c ∂μ ∂μ := by
    calc
      inner ℝ (K f) g = ∫ x, K f x * g x ∂μ := by
        rw [MeasureTheory.L2.inner_def]
        apply MeasureTheory.integral_congr_ae
        filter_upwards with x
        simp [mul_comm]
      _ = ∫ x, s.indicator (fun x ↦ K f x * c) x ∂μ := by
        apply MeasureTheory.integral_congr_ae
        filter_upwards [hg_ae] with x hx
        by_cases hx_mem : x ∈ s <;> simp [hx, hx_mem]
      _ = ∫ x in s, K f x * c ∂μ := by
        rw [MeasureTheory.integral_indicator hs]
      _ = ∫ x in s, (∫ y, k x y * f y ∂μ) * c ∂μ := by
        apply MeasureTheory.integral_congr_ae
        exact MeasureTheory.ae_restrict_of_ae <| (hK f).mono fun x hx ↦ by
          simp [kernelFunction_apply, hx]
      _ = ∫ x in s, ∫ y, k x y * f y * c ∂μ ∂μ := by
        apply MeasureTheory.integral_congr_ae
        exact MeasureTheory.ae_restrict_of_ae <|
          (kernelSection_memLp_ae (μ := μ) (k := k) h_kernel).mono fun x hx ↦ by
            have hf_int : MeasureTheory.Integrable (fun y ↦ k x y * f y) μ :=
              hx.integrable_mul (MeasureTheory.Lp.memLp f)
            simpa [mul_assoc, mul_left_comm, mul_comm] using
              (MeasureTheory.integral_const_mul c (fun y ↦ k x y * f y)).symm
  -- Rewrite the right pairing so it matches the same product integrand after swapping variables.
  have h_right :
      inner ℝ f (Kswap g) = ∫ y, ∫ x in s, k x y * f y * c ∂μ ∂μ := by
    calc
      inner ℝ f (Kswap g) = ∫ y, f y * Kswap g y ∂μ := by
        rw [MeasureTheory.L2.inner_def]
        apply MeasureTheory.integral_congr_ae
        filter_upwards with y
        simp [mul_comm]
      _ = ∫ y, f y * kernelFunction μ (fun x y ↦ k y x) g y ∂μ := by
        apply MeasureTheory.integral_congr_ae
        exact (hKswap g).mono fun y hy ↦ by simp [hy]
      _ = ∫ y, f y * ∫ x in s, k x y * c ∂μ ∂μ := by
        apply MeasureTheory.integral_congr_ae
        filter_upwards with y
        have h_indicator :
            (fun x ↦ k x y * g x) =ᵐ[μ] s.indicator (fun x ↦ k x y * c) := by
          filter_upwards [hg_ae] with x hx
          by_cases hx_mem : x ∈ s <;> simp [hx, hx_mem, mul_comm]
        calc
          f y * kernelFunction μ (fun x y ↦ k y x) g y
              = f y * ∫ x, k x y * g x ∂μ := by
                  rfl
          _ = f y * ∫ x, s.indicator (fun x ↦ k x y * c) x ∂μ := by
                rw [MeasureTheory.integral_congr_ae h_indicator]
          _ = f y * ∫ x in s, k x y * c ∂μ := by
                rw [MeasureTheory.integral_indicator hs]
      _ = ∫ y, ∫ x in s, k x y * f y * c ∂μ ∂μ := by
        apply MeasureTheory.integral_congr_ae
        filter_upwards with y
        simpa [mul_assoc, mul_left_comm, mul_comm] using
          (MeasureTheory.integral_const_mul (f y) (fun x ↦ k x y * c)).symm
  -- The two iterated integrals are equal by Fubini on the finite-by-sigma-finite product space.
  calc
    inner ℝ (K f) g = ∫ x in s, ∫ y, k x y * f y * c ∂μ ∂μ := h_left
    _ = ∫ y, ∫ x in s, k x y * f y * c ∂μ ∂μ := by
      simpa [Function.uncurry] using
        (MeasureTheory.integral_integral_swap
          (μ := μ.restrict s) (ν := μ) (f := fun x y ↦ k x y * f y * c) h_fubini)
    _ = inner ℝ f (Kswap g) := h_right.symm

/-- The adjoint of a Fredholm kernel operator realization realizes the swapped kernel. -/
theorem IsKernelOperator.adjoint_isKernelOperator_swap
    [MeasureTheory.SFinite μ]
    (h_kernel :
      MeasureTheory.MemLp (fun z : Ω × Ω ↦ k z.1 z.2) 2
        (MeasureTheory.Measure.prod μ μ))
    {K : MeasureTheory.Lp ℝ 2 μ →L[ℝ] MeasureTheory.Lp ℝ 2 μ}
    (hK : IsKernelOperator μ k K) :
    IsKernelOperator μ (fun x y ↦ k y x) (ContinuousLinearMap.adjoint K) := by
  -- Compare the adjoint with the swapped canonical realization on finite-measure
  -- indicator tests, then extend the equality to all `L²` vectors by density.
  let Kswap : MeasureTheory.Lp ℝ 2 μ →L[ℝ] MeasureTheory.Lp ℝ 2 μ :=
    kernelOperator μ (fun x y ↦ k y x) (kernel_swap_memLp (μ := μ) (k := k) h_kernel)
  have h_adjoint_eq_vec :
      ∀ g : MeasureTheory.Lp ℝ 2 μ, ContinuousLinearMap.adjoint K g = Kswap g := by
    intro g
    refine MeasureTheory.Lp.induction (p := (2 : ℝ≥0∞)) (μ := μ)
      (hp_ne_top := by simp)
      (motive := fun g : MeasureTheory.Lp ℝ 2 μ =>
        ContinuousLinearMap.adjoint K g = Kswap g)
      ?_ ?_ ?_ g
    · intro c s hs hμs
      -- The indicator base case follows from the finite-measure pairing identity.
      apply ext_inner_left ℝ
      intro f
      rw [ContinuousLinearMap.adjoint_inner_right]
      simpa [Kswap] using indicatorConst_pairing_adjoint_eq_swap
        (μ := μ) (k := k) h_kernel hK s hs hμs c f
    · intro f g hf hg _ hfg hgg
      -- Both operators are linear, so equality propagates across the additive induction step.
      calc
        ContinuousLinearMap.adjoint K (hf.toLp f + hg.toLp g)
            = ContinuousLinearMap.adjoint K (hf.toLp f) +
                ContinuousLinearMap.adjoint K (hg.toLp g) := by
                  rw [map_add]
        _ = Kswap (hf.toLp f) + Kswap (hg.toLp g) := by rw [hfg, hgg]
        _ = Kswap (hf.toLp f + hg.toLp g) := by rw [map_add]
    · -- The zero set of the continuous difference map is closed.
      exact isClosed_eq (ContinuousLinearMap.adjoint K).continuous Kswap.continuous
  have h_adjoint_eq : ContinuousLinearMap.adjoint K = Kswap := by
    ext g
    let u : Ω →ₘ[μ] ℝ := ((ContinuousLinearMap.adjoint K) g : Ω →ₘ[μ] ℝ)
    let v : Ω →ₘ[μ] ℝ := ((Kswap g : Ω →ₘ[μ] ℝ))
    have huv : u = v := by
      simpa [u, v] using
        congrArg (fun w : MeasureTheory.Lp ℝ 2 μ => (w : Ω →ₘ[μ] ℝ)) (h_adjoint_eq_vec g)
    rw [← u.mk_coeFn, ← v.mk_coeFn, MeasureTheory.AEEqFun.mk_eq_mk] at huv
    simpa [u, v] using huv
  -- Transport the swapped-kernel formula from the canonical realization across the operator
  -- equality proved by density.
  rw [h_adjoint_eq]
  exact kernelOperator_isKernelOperator (μ := μ) (k := fun x y ↦ k y x)
    (kernel_swap_memLp (μ := μ) (k := k) h_kernel)

/-- The adjoint of a Fredholm kernel operator realization equals any realization of the swapped
kernel. -/
theorem kernelOperator_adjoint_eq_swap
    [MeasureTheory.SFinite μ]
    (h_kernel :
      MeasureTheory.MemLp (fun z : Ω × Ω ↦ k z.1 z.2) 2
        (MeasureTheory.Measure.prod μ μ))
    {K K' : MeasureTheory.Lp ℝ 2 μ →L[ℝ] MeasureTheory.Lp ℝ 2 μ}
    (hK : IsKernelOperator μ k K)
    (hK' : IsKernelOperator μ (fun x y ↦ k y x) K') :
    ContinuousLinearMap.adjoint K = K' := by
  exact kernelOperator_ext μ (fun x y ↦ k y x)
    (IsKernelOperator.adjoint_isKernelOperator_swap μ k h_kernel hK) hK'

/-- An almost-everywhere symmetric Fredholm kernel induces a self-adjoint bounded operator on
real `L²(Ω)`. -/
theorem kernelOperator_isSelfAdjoint_of_ae_symmetric
    [MeasureTheory.SFinite μ]
    (h_kernel :
      MeasureTheory.MemLp (fun z : Ω × Ω ↦ k z.1 z.2) 2
        (MeasureTheory.Measure.prod μ μ))
    (h_symm :
      (fun z : Ω × Ω ↦ k z.1 z.2) =ᵐ[MeasureTheory.Measure.prod μ μ]
        fun z ↦ k z.2 z.1)
    {K : MeasureTheory.Lp ℝ 2 μ →L[ℝ] MeasureTheory.Lp ℝ 2 μ}
    (hK : IsKernelOperator μ k K) :
    IsSelfAdjoint K := by
  -- Use product-a.e. symmetry to show that `K` itself realizes the swapped
  -- kernel, then compare it with the adjoint via the swapped-kernel uniqueness theorem.
  have hKswap : IsKernelOperator μ (fun x y ↦ k y x) K := by
    intro f
    -- The product-a.e. symmetry yields a.e. symmetry on almost every section.
    have h_sections : ∀ᵐ x ∂μ, (fun y ↦ k x y) =ᵐ[μ] fun y ↦ k y x := by
      simpa [Function.uncurry] using
        (MeasureTheory.Measure.ae_ae_eq_of_ae_eq_uncurry
          (μ := μ) (ν := μ) (f := k) (g := fun x y ↦ k y x) h_symm)
    filter_upwards [hK f, h_sections] with x hxK hxsec
    -- For each good section, the defining integrals agree by pointwise kernel symmetry.
    have h_integral :
        ∫ y, k x y * f y ∂μ = ∫ y, k y x * f y ∂μ := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards [hxsec] with y hy
      simp [hy]
    calc
      K f x = kernelFunction μ k f x := hxK
      _ = ∫ y, k x y * f y ∂μ := rfl
      _ = ∫ y, k y x * f y ∂μ := h_integral
      _ = kernelFunction μ (fun x y ↦ k y x) f x := rfl
  -- Both `K` and `K†` realize the swapped kernel, so uniqueness forces equality.
  have h_adjoint_eq :
      ContinuousLinearMap.adjoint K = K :=
    kernelOperator_ext μ (fun x y ↦ k y x)
      (IsKernelOperator.adjoint_isKernelOperator_swap μ k h_kernel hK) hKswap
  simpa using (ContinuousLinearMap.isSelfAdjoint_iff'.2 h_adjoint_eq)

/-- A pointwise symmetric Fredholm kernel induces a self-adjoint bounded operator on real
`L²(Ω)`. -/
theorem kernelOperator_isSelfAdjoint_of_symmetric
    [MeasureTheory.SFinite μ]
    (h_kernel :
      MeasureTheory.MemLp (fun z : Ω × Ω ↦ k z.1 z.2) 2
        (MeasureTheory.Measure.prod μ μ))
    (h_symm : ∀ x y, k x y = k y x)
    {K : MeasureTheory.Lp ℝ 2 μ →L[ℝ] MeasureTheory.Lp ℝ 2 μ}
    (hK : IsKernelOperator μ k K) :
    IsSelfAdjoint K := by
  exact kernelOperator_isSelfAdjoint_of_ae_symmetric μ k h_kernel
    (Filter.Eventually.of_forall fun z ↦ h_symm z.1 z.2) hK

end RealL2

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Topology.Order.Monotone
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Laplace transforms of nonnegative random variables

The Laplace transform of an almost everywhere nonnegative random variable
is smooth for positive parameters. Its signed derivatives are expectations
of powers with exponential damping. As the parameter decreases to zero,
the signed derivative converges in the extended nonnegative reals to the
corresponding moment. An analytic extension at zero gives finite moments
and identifies them with its signed derivatives there.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 6.
-/

public section

open Filter MeasureTheory Set
open scoped ProbabilityTheory Topology ENNReal

namespace ProbabilityTheory

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

-- Proof sketch: for every `λ ≥ 0`, the integrand `ω ↦ exp (-(λ * X ω))` is bounded by `1` on the
-- almost-everywhere set where `0 ≤ X ω`, hence it is integrable on a probability space. This gives
-- `Ici 0 ⊆ integrableExpSet (-X) P`, so every `λ > 0` belongs to the interior.
/-- A measurable, almost-everywhere nonnegative random variable on a probability space has
Laplace transform defined on the open right half-line. -/
theorem Ioi_subset_interior_integrableExpSet_neg_of_nonneg
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX_meas : Measurable X) (hX_nonneg : ∀ᵐ ω ∂P, 0 ≤ X ω) :
    Ioi (0 : ℝ) ⊆ interior (integrableExpSet (-X) P) := by
  have h_nonneg_mem : Ici (0 : ℝ) ⊆ integrableExpSet (-X) P := by
    intro s hs
    refine Integrable.mono'
      (integrable_const (1 : ℝ))
      ((hX_meas.neg.const_mul s).exp.aestronglyMeasurable) ?_
    filter_upwards [hX_nonneg] with ω hω
    have hsX : 0 ≤ s * X ω := mul_nonneg hs hω
    have hle : Real.exp (-(s * X ω)) ≤ 1 := by
      simpa using Real.exp_le_one_iff.mpr (by linarith : -(s * X ω) ≤ 0)
    simpa [Pi.neg_apply, neg_mul, mul_comm, mul_left_comm, mul_assoc,
      abs_of_nonneg (Real.exp_pos _).le] using hle
  intro t ht
  exact (interior_mono h_nonneg_mem) (by simpa [interior_Ici] using ht)

-- Proof sketch: rewrite the Laplace transform as the moment-generating function `mgf (-X) P`,
-- place `λ` in `interior (integrableExpSet (-X) P)` using the preceding lemma, and then apply the
-- canonical identity `ProbabilityTheory.iteratedDeriv_mgf`.
/-- For a measurable, almost-everywhere nonnegative random variable `X` on a probability space,
the Laplace transform `λ ↦ P[fun ω ↦ exp (-(λ * X ω))] = mgf (-X) P λ` has `n`th derivative
`P[fun ω ↦ (-(X ω)) ^ n * exp (-(λ * X ω))]` for every `λ > 0`. -/
theorem iteratedDeriv_laplaceTransform_eq
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX_meas : Measurable X) (hX_nonneg : ∀ᵐ ω ∂P, 0 ≤ X ω) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv n (mgf (-X) P) t =
      P[fun ω ↦ (-(X ω)) ^ n * Real.exp (-(t * X ω))] := by
  have ht_mem : t ∈ interior (integrableExpSet (-X) P) :=
    Ioi_subset_interior_integrableExpSet_neg_of_nonneg hX_meas hX_nonneg ht
  simpa [Pi.neg_apply, neg_mul, mul_comm, mul_left_comm, mul_assoc] using
    iteratedDeriv_mgf ht_mem n

-- Proof sketch: once `λ > 0` is known to lie in the interior of `integrableExpSet (-X) P`, the
-- Laplace transform is analytic there by `ProbabilityTheory.analyticOn_mgf`; analyticity on an
-- open neighborhood implies `C^∞` regularity on `Set.Ioi 0`.
/-- The Laplace transform of a measurable, almost-everywhere nonnegative random variable on a
probability space is infinitely differentiable on `(0, ∞)`. -/
theorem laplaceTransform_contDiffOn
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX_meas : Measurable X) (hX_nonneg : ∀ᵐ ω ∂P, 0 ≤ X ω) :
    ContDiffOn ℝ ⊤ (mgf (-X) P) (Ioi (0 : ℝ)) := by
  refine (analyticOn_mgf.mono ?_).contDiffOn_of_completeSpace
  exact Ioi_subset_interior_integrableExpSet_neg_of_nonneg hX_meas hX_nonneg

-- Proof sketch: specialize the preceding `n`th-derivative formula to `n = 1` and factor the minus
-- sign outside the expectation.
/-- For a measurable, almost-everywhere nonnegative random variable on a probability space,
the first derivative of the Laplace transform at `λ > 0` is `-P[X * exp (-λ X)]`. -/
theorem deriv_laplaceTransform_eq
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX_meas : Measurable X) (hX_nonneg : ∀ᵐ ω ∂P, 0 ≤ X ω) {t : ℝ} (ht : 0 < t) :
    deriv (mgf (-X) P) t =
      -(P[fun ω ↦ X ω * Real.exp (-(t * X ω))]) := by
  have ht_mem : t ∈ interior (integrableExpSet (-X) P) :=
    Ioi_subset_interior_integrableExpSet_neg_of_nonneg hX_meas hX_nonneg ht
  simpa [Pi.neg_apply, neg_mul, mul_comm, mul_left_comm, mul_assoc, integral_neg] using
    deriv_mgf ht_mem

-- Proof sketch: specialize the general `n`th-derivative formula to `n = 2` and use
-- `(-(X ω)) ^ 2 = (X ω) ^ 2`.
/-- For a measurable, almost-everywhere nonnegative random variable on a probability space,
the second derivative of the Laplace transform at `λ > 0` is `P[X^2 * exp (-λ X)]`. -/
theorem second_iteratedDeriv_laplaceTransform_eq
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX_meas : Measurable X) (hX_nonneg : ∀ᵐ ω ∂P, 0 ≤ X ω) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv 2 (mgf (-X) P) t =
      P[fun ω ↦ (X ω) ^ 2 * Real.exp (-(t * X ω))] := by
  have ht_mem : t ∈ interior (integrableExpSet (-X) P) :=
    Ioi_subset_interior_integrableExpSet_neg_of_nonneg hX_meas hX_nonneg ht
  simpa [Pi.neg_apply, neg_mul, mul_comm, mul_left_comm, mul_assoc] using
    iteratedDeriv_mgf ht_mem 2

/-- The nonnegative Laplace-moment kernel
`t ↦ ∫ X^n * exp (-t X) dP` written in `ENNReal`. -/
noncomputable def laplaceMomentKernel (P : Measure Ω) (X : Ω → ℝ) (n : ℕ) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal ((X ω) ^ n * Real.exp (-(t * X ω))) ∂P

/-- For a measurable, almost-everywhere nonnegative random variable on a probability space,
multiplying the `n`th Laplace derivative at a positive parameter by `(-1)^n` and applying
`ENNReal.ofReal` gives the nonnegative Laplace-moment kernel. -/
lemma signedIteratedDeriv_eq_laplaceMomentKernel
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX_meas : Measurable X) (hX_nonneg : ∀ᵐ ω ∂P, 0 ≤ X ω) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (((-1 : ℝ) ^ n) * iteratedDeriv n (mgf (-X) P) t) =
      laplaceMomentKernel P X n t := by
  have ht_mem : t ∈ interior (integrableExpSet (-X) P) :=
    Ioi_subset_interior_integrableExpSet_neg_of_nonneg hX_meas hX_nonneg ht
  have h_int_raw :
      Integrable (fun ω ↦ (-(X ω)) ^ n * Real.exp (-(t * X ω))) P := by
    -- The standard exponential-moment lemma gives integrability for the unsigned derivative kernel.
    simpa [Pi.neg_apply, neg_mul, mul_comm, mul_left_comm, mul_assoc] using
      ProbabilityTheory.integrable_pow_mul_exp_of_mem_interior_integrableExpSet
        (X := -X) (μ := P) ht_mem n
  have h_sign :
      ∀ ω,
        ((-1 : ℝ) ^ n) * ((-(X ω)) ^ n * Real.exp (-(t * X ω))) =
          (X ω) ^ n * Real.exp (-(t * X ω)) := by
    intro ω
    have hpow :
        ((-1 : ℝ) ^ n) * (-(X ω)) ^ n = (X ω) ^ n := by
      have hnegpow : (-(X ω)) ^ n = (-1 : ℝ) ^ n * (X ω) ^ n := by
        simpa using (neg_pow (X ω) n)
      have hsq : ((-1 : ℝ) ^ n) * (-1 : ℝ) ^ n = (1 : ℝ) := by
        rw [← pow_add]
        simp
      calc
        ((-1 : ℝ) ^ n) * (-(X ω)) ^ n = ((-1 : ℝ) ^ n) * ((-1 : ℝ) ^ n * (X ω) ^ n) := by
            rw [hnegpow]
        _ = (((-1 : ℝ) ^ n) * (-1 : ℝ) ^ n) * (X ω) ^ n := by ring
        _ = (X ω) ^ n := by rw [hsq, one_mul]
    calc
      ((-1 : ℝ) ^ n) * ((-(X ω)) ^ n * Real.exp (-(t * X ω))) =
          (((-1 : ℝ) ^ n) * (-(X ω)) ^ n) * Real.exp (-(t * X ω)) := by ring
      _ = (X ω) ^ n * Real.exp (-(t * X ω)) := by rw [hpow]
  have h_int :
      Integrable (fun ω ↦ (X ω) ^ n * Real.exp (-(t * X ω))) P := by
    -- The sign correction converts the derivative kernel into a nonnegative integrand.
    have h_signed :
        Integrable
          (fun ω ↦ ((-1 : ℝ) ^ n) * ((-(X ω)) ^ n * Real.exp (-(t * X ω)))) P :=
      h_int_raw.const_mul ((-1 : ℝ) ^ n)
    convert h_signed using 1
    ext ω
    exact (h_sign ω).symm
  have h_nonneg :
      0 ≤ᵐ[P] fun ω ↦ (X ω) ^ n * Real.exp (-(t * X ω)) := by
    -- Nonnegativity comes from `X ≥ 0` almost everywhere and positivity of the exponential.
    filter_upwards [hX_nonneg] with ω hω
    exact mul_nonneg (pow_nonneg hω _) (Real.exp_pos _).le
  -- Rewrite the derivative as an integral and then transport it to a lower integral in `ENNReal`.
  rw [iteratedDeriv_laplaceTransform_eq hX_meas hX_nonneg n ht]
  calc
    ENNReal.ofReal
        (((-1 : ℝ) ^ n) *
          ∫ ω, (-(X ω)) ^ n * Real.exp (-(t * X ω)) ∂P) =
      ENNReal.ofReal
        (∫ ω, ((-1 : ℝ) ^ n) * ((-(X ω)) ^ n * Real.exp (-(t * X ω))) ∂P) := by
          rw [← integral_const_mul]
    _ = ENNReal.ofReal (∫ ω, (X ω) ^ n * Real.exp (-(t * X ω)) ∂P) := by
          congr 1
          apply integral_congr_ae
          exact Eventually.of_forall h_sign
    _ = laplaceMomentKernel P X n t := by
          rw [laplaceMomentKernel, MeasureTheory.ofReal_integral_eq_lintegral_ofReal h_int h_nonneg]

/-- For an almost-everywhere nonnegative function and any measure, the Laplace-moment kernel
decreases as the real Laplace parameter grows. -/
lemma antitone_laplaceMomentKernel
    {P : Measure Ω} {X : Ω → ℝ}
    (hX_nonneg : ∀ᵐ ω ∂P, 0 ≤ X ω) (n : ℕ) :
    Antitone (laplaceMomentKernel P X n) := by
  intro s t hst
  -- Compare the kernels pointwise and lift the inequality through the lower integral.
  refine lintegral_mono_ae ?_
  filter_upwards [hX_nonneg] with ω hω
  have hmul : s * X ω ≤ t * X ω := mul_le_mul_of_nonneg_right hst hω
  have hexp : Real.exp (-(t * X ω)) ≤ Real.exp (-(s * X ω)) := by
    exact Real.exp_le_exp.mpr (by linarith)
  have hpow : 0 ≤ (X ω) ^ n := pow_nonneg hω _
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hexp hpow)

/-- For an almost-everywhere nonnegative function and any measure, the Laplace-moment kernel
at a nonnegative parameter is bounded above by the plain `n`th moment. -/
lemma laplaceMomentKernel_le_moment
    {P : Measure Ω} {X : Ω → ℝ}
    (hX_nonneg : ∀ᵐ ω ∂P, 0 ≤ X ω) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    laplaceMomentKernel P X n t ≤ ∫⁻ ω, ENNReal.ofReal ((X ω) ^ n) ∂P := by
  -- The exponential factor is at most `1` on the almost-everywhere nonnegative set.
  refine lintegral_mono_ae ?_
  filter_upwards [hX_nonneg] with ω hω
  have htx : 0 ≤ t * X ω := mul_nonneg ht hω
  have hexp : Real.exp (-(t * X ω)) ≤ 1 := by
    simpa using Real.exp_le_one_iff.mpr (by linarith : -(t * X ω) ≤ 0)
  have hpow : 0 ≤ (X ω) ^ n := pow_nonneg hω _
  exact ENNReal.ofReal_le_ofReal (by
    simpa using mul_le_mul_of_nonneg_left hexp hpow)

/-- For a measurable, almost-everywhere nonnegative random variable on a probability space,
the Laplace-moment kernel along `((k : ℝ) + 1)⁻¹` converges upward to the full `n`th moment. -/
lemma tendsto_laplaceMomentKernel_invNat
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX_meas : Measurable X) (hX_nonneg : ∀ᵐ ω ∂P, 0 ≤ X ω) (n : ℕ) :
    Tendsto
      (fun k : ℕ ↦ laplaceMomentKernel P X n (((k : ℝ) + 1)⁻¹))
      atTop
      (𝓝 (∫⁻ ω, ENNReal.ofReal ((X ω) ^ n) ∂P)) := by
  let u : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hu_tendsto : Tendsto u atTop (𝓝 0) := by
    have hu_tendsto' :
        Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [u, one_div] using hu_tendsto'
  -- Apply monotone convergence to the increasing sequence of truncated kernels.
  refine MeasureTheory.lintegral_tendsto_of_tendsto_of_monotone ?_ ?_ ?_
  · intro k
    -- Each kernel term is measurable because it is built from measurable powers and exponentials.
    simpa [laplaceMomentKernel, u, neg_mul, mul_comm, mul_left_comm, mul_assoc] using
      ((((hX_meas.pow_const n).mul ((hX_meas.const_mul (-(u k))).exp)).aemeasurable).ennreal_ofReal)
  · -- For each sample path with `X ω ≥ 0`, shrinking `u k` increases the exponential factor.
    filter_upwards [hX_nonneg] with ω hω
    intro i j hij
    have hij' : (i : ℝ) + 1 ≤ (j : ℝ) + 1 := by
      exact_mod_cast Nat.succ_le_succ hij
    have hu_le : u j ≤ u i := by
      dsimp [u]
      simpa [one_div] using one_div_le_one_div_of_le (by positivity) hij'
    have hmul : u j * X ω ≤ u i * X ω := mul_le_mul_of_nonneg_right hu_le hω
    have hexp : Real.exp (-(u i * X ω)) ≤ Real.exp (-(u j * X ω)) := by
      exact Real.exp_le_exp.mpr (by linarith)
    have hpow : 0 ≤ (X ω) ^ n := pow_nonneg hω _
    simpa [laplaceMomentKernel, u] using
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hexp hpow)
  · -- Pointwise, the exponential term tends to `1`, so the kernel tends to the full moment.
    filter_upwards [hX_nonneg] with ω hω
    have hmul :
        Tendsto (fun k : ℕ ↦ u k * X ω) atTop (𝓝 (0 : ℝ)) := by
      simpa using hu_tendsto.mul_const (X ω)
    have hexp :
        Tendsto (fun k : ℕ ↦ Real.exp (-(u k * X ω))) atTop (𝓝 (Real.exp 0)) := by
      simpa [Function.comp_def] using
        Real.continuous_exp.continuousAt.tendsto.comp (Filter.Tendsto.neg hmul)
    have hreal :
        Tendsto
          (fun k : ℕ ↦ (X ω) ^ n * Real.exp (-(u k * X ω)))
          atTop
          (𝓝 ((X ω) ^ n * 1)) := by
      simpa using hexp.const_mul ((X ω) ^ n)
    simpa [u, laplaceMomentKernel, Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto ((X ω) ^ n * 1)).comp hreal

/-- For a measurable, almost-everywhere nonnegative random variable on a probability space,
the supremum of the Laplace-moment kernel over positive parameters is the full `n`th moment. -/
lemma sSup_image_laplaceMomentKernel_eq
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX_meas : Measurable X) (hX_nonneg : ∀ᵐ ω ∂P, 0 ≤ X ω) (n : ℕ) :
    sSup (laplaceMomentKernel P X n '' Ioi (0 : ℝ)) =
      ∫⁻ ω, ENNReal.ofReal ((X ω) ^ n) ∂P := by
  have h_upper :
      sSup (laplaceMomentKernel P X n '' Ioi (0 : ℝ)) ≤
        ∫⁻ ω, ENNReal.ofReal ((X ω) ^ n) ∂P := by
    -- Every positive-parameter kernel value is bounded by the untruncated moment.
    refine sSup_le ?_
    rintro _ ⟨t, ht, rfl⟩
    exact laplaceMomentKernel_le_moment hX_nonneg n ht.le
  have h_seq :
      Tendsto
        (fun k : ℕ ↦ laplaceMomentKernel P X n (((k : ℝ) + 1)⁻¹))
        atTop
        (𝓝 (∫⁻ ω, ENNReal.ofReal ((X ω) ^ n) ∂P)) :=
    tendsto_laplaceMomentKernel_invNat hX_meas hX_nonneg n
  have h_lower :
      ∫⁻ ω, ENNReal.ofReal ((X ω) ^ n) ∂P ≤
        sSup (laplaceMomentKernel P X n '' Ioi (0 : ℝ)) := by
    -- The approximating sequence lies in the image, so its limit also lies below the supremum.
    have h_event :
        ∀ᶠ k : ℕ in atTop,
          laplaceMomentKernel P X n (((k : ℝ) + 1)⁻¹) ∈
            Iic (sSup (laplaceMomentKernel P X n '' Ioi (0 : ℝ))) := by
      filter_upwards with k
      have hk :
          laplaceMomentKernel P X n (((k : ℝ) + 1)⁻¹) ∈
            laplaceMomentKernel P X n '' Ioi (0 : ℝ) := by
        have hk_pos : 0 < (((k : ℝ) + 1)⁻¹ : ℝ) := by
          exact inv_pos.2 (by positivity)
        exact ⟨((k : ℝ) + 1)⁻¹, hk_pos, rfl⟩
      exact le_sSup hk
    exact isClosed_Iic.mem_of_tendsto h_seq h_event
  exact le_antisymm h_upper h_lower

-- Proof sketch: rewrite `(-1)^n * F^(n)(λ)` using the derivative formula above as the truncated
-- moment `∫ X^n exp (-λX) dP`, then apply monotone convergence as `λ ↓ 0`.
/-- For a measurable, almost-everywhere nonnegative random variable on a probability space,
the right limit at zero of the signed `n`th Laplace derivative recovers the possibly infinite
`n`th nonnegative moment in `ENNReal`. -/
theorem tendsto_ofReal_signed_iteratedDeriv_laplaceTransform_right_zero
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX_meas : Measurable X) (hX_nonneg : ∀ᵐ ω ∂P, 0 ≤ X ω) (n : ℕ) :
    Tendsto
      (fun t : ℝ ↦ ENNReal.ofReal (((-1 : ℝ) ^ n) * iteratedDeriv n (mgf (-X) P) t))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫⁻ ω, ENNReal.ofReal ((X ω) ^ n) ∂P)) := by
  -- Route correction: rewrite the derivative into a single antitone ENNReal kernel first, then
  -- identify the right-limit value through an explicit monotone approximation sequence.
  have h_kernel_tendsto :
      Tendsto (laplaceMomentKernel P X n) (𝓝[>] (0 : ℝ))
        (𝓝 (sSup (laplaceMomentKernel P X n '' Ioi (0 : ℝ)))) :=
    (antitone_laplaceMomentKernel hX_nonneg n).tendsto_nhdsGT 0
  have hsSup :
      sSup (laplaceMomentKernel P X n '' Ioi (0 : ℝ)) =
        ∫⁻ ω, ENNReal.ofReal ((X ω) ^ n) ∂P :=
    sSup_image_laplaceMomentKernel_eq hX_meas hX_nonneg n
  have h_eventually_eq :
      (fun t : ℝ ↦ ENNReal.ofReal (((-1 : ℝ) ^ n) * iteratedDeriv n (mgf (-X) P) t)) =ᶠ[𝓝[>] 0]
        laplaceMomentKernel P X n := by
    -- On the right-neighborhood of `0`, every parameter is positive, so the normalization lemma
    -- applies pointwise.
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    exact signedIteratedDeriv_eq_laplaceMomentKernel hX_meas hX_nonneg n ht.1
  exact hsSup ▸ Filter.Tendsto.congr' h_eventually_eq.symm h_kernel_tendsto

/-- If the Laplace transform of an almost-everywhere nonnegative real random variable agrees
on the positive half-line with a function `F` analytic at zero, then every natural power is
integrable and its moment is the corresponding signed derivative of `F` at zero. -/
theorem integrable_pow_and_moment_eq_of_analytic_laplace_model
    {μ : Measure Ω} [IsProbabilityMeasure μ] (X : Ω → ℝ) (F : ℝ → ℝ)
    (hX_ae : AEMeasurable X μ) (hX_nonneg : ∀ᵐ ω ∂μ, 0 ≤ X ω)
    (h_analytic : AnalyticAt ℝ F 0) (h_eq : Set.EqOn (mgf (-X) μ) F (Set.Ioi 0))
    (k : ℕ) :
    Integrable (fun ω ↦ X ω ^ k) μ ∧
      moment X k μ = (-1 : ℝ) ^ k * iteratedDeriv k F 0 := by
  let Xm : Ω → ℝ := hX_ae.mk X
  have hXm_meas : Measurable Xm := hX_ae.measurable_mk
  have hX_eq_Xm : X =ᵐ[μ] Xm := hX_ae.ae_eq_mk
  have hXm_nonneg : ∀ᵐ ω ∂μ, 0 ≤ Xm ω := by
    filter_upwards [hX_nonneg, hX_eq_Xm] with ω hω hω_eq
    simpa [hω_eq] using hω
  have h_eqOn :
      Set.EqOn (mgf (-Xm) μ) F (Set.Ioi (0 : ℝ)) := by
    intro r hr
    calc
      mgf (-Xm) μ r = mgf (-X) μ r := by
        rw [ProbabilityTheory.mgf, ProbabilityTheory.mgf]
        refine integral_congr_ae ?_
        filter_upwards [hX_eq_Xm] with ω hω_eq
        simp [hω_eq]
      _ = F r := h_eq hr
  have h_iterEq :
      Set.EqOn (iteratedDeriv k (mgf (-Xm) μ))
        (iteratedDeriv k F) (Set.Ioi (0 : ℝ)) := by
    intro r hr
    have h_open : IsOpen (Set.Ioi (0 : ℝ)) := isOpen_Ioi
    have h_within :=
      iteratedDerivWithin_congr (n := k) (s := Set.Ioi (0 : ℝ)) h_eqOn
    -- Proof comment: on the open right half-line, the iterated derivatives agree because the
    -- transform agrees there with the measurable-representative mgf.
    calc
      iteratedDeriv k (mgf (-Xm) μ) r =
          iteratedDerivWithin k (mgf (-Xm) μ) (Set.Ioi (0 : ℝ)) r := by
            symm
            exact iteratedDerivWithin_of_isOpen (n := k) (f := mgf (-Xm) μ) h_open hr
      _ =
          iteratedDerivWithin k F (Set.Ioi (0 : ℝ))
            r :=
        h_within hr
      _ = iteratedDeriv k F r := by
            exact iteratedDerivWithin_of_isOpen
              (n := k) (f := F) h_open hr
  have h_limit_mgf :
      Tendsto
        (fun t : ℝ ↦ ENNReal.ofReal (((-1 : ℝ) ^ k) * iteratedDeriv k (mgf (-Xm) μ) t))
        (𝓝[>] (0 : ℝ))
        (𝓝 (∫⁻ ω, ENNReal.ofReal ((Xm ω) ^ k) ∂μ)) :=
    tendsto_ofReal_signed_iteratedDeriv_laplaceTransform_right_zero hXm_meas hXm_nonneg k
  have h_eventually_eq :
      (fun t : ℝ ↦ ENNReal.ofReal (((-1 : ℝ) ^ k) * iteratedDeriv k (mgf (-Xm) μ) t)) =ᶠ[𝓝[>] 0]
        (fun t : ℝ ↦
          ENNReal.ofReal
            (((-1 : ℝ) ^ k) * iteratedDeriv k F t)) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    rw [h_iterEq ht.1]
  have h_limit_transform :
      Tendsto
        (fun t : ℝ ↦
          ENNReal.ofReal
            (((-1 : ℝ) ^ k) * iteratedDeriv k F t))
        (𝓝[>] (0 : ℝ))
        (𝓝 (∫⁻ ω, ENNReal.ofReal ((Xm ω) ^ k) ∂μ)) := by
    exact Filter.Tendsto.congr' h_eventually_eq h_limit_mgf
  have h_iterCont :
      ContinuousAt
        (fun r : ℝ ↦ iteratedDeriv k F r) 0 := by
    simpa [iteratedDeriv_eq_iterate] using (h_analytic.iterated_deriv k).continuousAt
  have h_signedCont :
      ContinuousAt
        (fun r : ℝ ↦
          ((-1 : ℝ) ^ k) * iteratedDeriv k F r)
        0 :=
    h_iterCont.const_mul ((-1 : ℝ) ^ k)
  have h_limit_value :
      Tendsto
        (fun r : ℝ ↦
          ENNReal.ofReal
            (((-1 : ℝ) ^ k) * iteratedDeriv k F r))
        (𝓝[>] (0 : ℝ))
        (𝓝
          (ENNReal.ofReal
            (((-1 : ℝ) ^ k) * iteratedDeriv k F 0))) := by
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (h_signedCont.tendsto.mono_left nhdsWithin_le_nhds)
  have h_lintegral :
      ∫⁻ ω, ENNReal.ofReal ((Xm ω) ^ k) ∂μ =
        ENNReal.ofReal
          (((-1 : ℝ) ^ k) * iteratedDeriv k F 0) :=
    tendsto_nhds_unique h_limit_transform h_limit_value
  have h_signed_nonneg_pos :
      ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
        0 ≤ ((-1 : ℝ) ^ k) * iteratedDeriv k F r := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with r hr
    have h_sign :
        ∀ ω,
          ((-1 : ℝ) ^ k) * ((-(Xm ω)) ^ k * Real.exp (-(r * Xm ω))) =
            (Xm ω) ^ k * Real.exp (-(r * Xm ω)) := by
      intro ω
      have hpow :
          ((-1 : ℝ) ^ k) * (-(Xm ω)) ^ k = (Xm ω) ^ k := by
        calc
          ((-1 : ℝ) ^ k) * (-(Xm ω)) ^ k =
              ((-1 : ℝ) ^ k) * (((-1 : ℝ) * Xm ω) ^ k) := by
                congr 1
                ring
          _ = ((-1 : ℝ) ^ k) * (((-1 : ℝ) ^ k) * (Xm ω) ^ k) := by
                rw [mul_pow]
          _ = ((((-1 : ℝ) ^ k) * (-1 : ℝ) ^ k) * (Xm ω) ^ k) := by ring
          _ = (Xm ω) ^ k := by
                rw [← pow_add]
                simp
      calc
        ((-1 : ℝ) ^ k) * ((-(Xm ω)) ^ k * Real.exp (-(r * Xm ω))) =
            (((-1 : ℝ) ^ k) * (-(Xm ω)) ^ k) * Real.exp (-(r * Xm ω)) := by ring
        _ = (Xm ω) ^ k * Real.exp (-(r * Xm ω)) := by rw [hpow]
    rw [← h_iterEq hr.1, iteratedDeriv_laplaceTransform_eq hXm_meas hXm_nonneg k hr.1]
    calc
      ((-1 : ℝ) ^ k) * ∫ ω, (-(Xm ω)) ^ k * Real.exp (-(r * Xm ω)) ∂μ =
          ∫ ω, ((-1 : ℝ) ^ k) * ((-(Xm ω)) ^ k * Real.exp (-(r * Xm ω))) ∂μ := by
            rw [← integral_const_mul]
      _ = ∫ ω, (Xm ω) ^ k * Real.exp (-(r * Xm ω)) ∂μ := by
            refine integral_congr_ae (Eventually.of_forall h_sign)
      _ ≥ 0 := by
            refine integral_nonneg_of_ae ?_
            filter_upwards [hXm_nonneg] with ω hω
            exact mul_nonneg (pow_nonneg hω _) (Real.exp_pos _).le
  have h_signed_nonneg :
      0 ≤ ((-1 : ℝ) ^ k) * iteratedDeriv k F 0 := by
    have h_tendsto_signed :
        Tendsto
          (fun r : ℝ ↦
            ((-1 : ℝ) ^ k) * iteratedDeriv k F r)
          (𝓝[>] (0 : ℝ))
          (𝓝 (((-1 : ℝ) ^ k) * iteratedDeriv k F 0)) :=
      h_signedCont.tendsto.mono_left nhdsWithin_le_nhds
    have h_nonneg_mem :
        ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
          ((-1 : ℝ) ^ k) * iteratedDeriv k F r ∈
            Set.Ici (0 : ℝ) := h_signed_nonneg_pos
    exact IsClosed.mem_of_tendsto isClosed_Ici h_tendsto_signed h_nonneg_mem
  have h_pow_nonneg_Xm : 0 ≤ᵐ[μ] fun ω ↦ (Xm ω) ^ k := by
    filter_upwards [hXm_nonneg] with ω hω
    exact pow_nonneg hω _
  have h_pow_int_Xm :
      Integrable (fun ω ↦ (Xm ω) ^ k) μ := by
    have h_meas_enn :
        AEMeasurable (fun ω ↦ ENNReal.ofReal ((Xm ω) ^ k)) μ := by
      fun_prop
    have h_lintegral_ne_top :
        ∫⁻ ω, ENNReal.ofReal ((Xm ω) ^ k) ∂μ ≠ ∞ := by
      rw [h_lintegral]
      exact ENNReal.ofReal_ne_top
    refine (integrable_toReal_of_lintegral_ne_top h_meas_enn h_lintegral_ne_top).congr ?_
    filter_upwards [hXm_nonneg] with ω hω
    simp [ENNReal.toReal_ofReal, pow_nonneg hω]
  have h_pow_eq : (fun ω ↦ X ω ^ k) =ᵐ[μ] fun ω ↦ Xm ω ^ k := by
    filter_upwards [hX_eq_Xm] with ω hω
    rw [hω]
  refine ⟨h_pow_int_Xm.congr h_pow_eq.symm, ?_⟩
  have h_moment_eq : moment X k μ = moment Xm k μ := by
    exact integral_congr_ae h_pow_eq
  have h_moment_nonneg_Xm : 0 ≤ moment Xm k μ := by
    rw [moment_def]
    exact integral_nonneg_of_ae h_pow_nonneg_Xm
  rw [h_moment_eq, ← ENNReal.ofReal_eq_ofReal_iff h_moment_nonneg_Xm h_signed_nonneg]
  change ENNReal.ofReal (∫ ω, Xm ω ^ k ∂μ) = _
  rwa [ofReal_integral_eq_lintegral_ofReal h_pow_int_Xm h_pow_nonneg_Xm]

end ProbabilityTheory

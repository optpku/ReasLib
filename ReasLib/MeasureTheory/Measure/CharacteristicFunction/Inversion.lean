/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.MeasureTheory.Measure.CharacteristicFunction.Fourier
import ReasLib.MeasureTheory.Integral.Scheffe
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Tactic.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourier inversion for characteristic functions

A probability measure on the real line with an integrable characteristic
function has a Lebesgue density given by the real part of its suitably rescaled
inverse Fourier transform. Gaussian smoothing yields nonnegativity and
integrability of the density. The density is continuous, and its absolute
value is bounded by the integral of the norm of the characteristic function.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 15.
-/

public section

open Filter MeasureTheory
open scoped ENNReal FourierTransform MeasureTheory NNReal ProbabilityTheory Topology

noncomputable section

namespace MeasureTheory

open ProbabilityTheory

/-- The real part of the inverse Fourier transform of the characteristic function of a real
measure, with the frequency rescaled by `-2π`. -/
@[expose] def charFunInversionDensity (μ : Measure ℝ) : ℝ → ℝ :=
  fun x ↦ Complex.re ((𝓕⁻ fun t : ℝ ↦ charFun μ (-2 * Real.pi * t)) x)

variable (μ : Measure ℝ)

/-- Rescaling the argument of an integrable characteristic function by `-2π` preserves
integrability. -/
private lemma integrable_scaledCharFun
    (hφ : Integrable (charFun μ) volume) :
    Integrable (fun t : ℝ ↦ charFun μ (-2 * Real.pi * t)) := by
  -- Proof comment: scalar multiplication by a nonzero real number preserves `L¹`-integrability.
  exact hφ.comp_mul_left' (R := -2 * Real.pi) (mul_ne_zero (by norm_num) Real.pi_ne_zero)

/-- The inverse-Fourier density is the real part of the forward Fourier transform of
the rescaled characteristic function, evaluated at the reflected point. -/
lemma charFunInversionDensity_eq_re_fourier :
    charFunInversionDensity μ =
      fun x ↦ Complex.re ((𝓕 fun t : ℝ ↦ charFun μ (-2 * Real.pi * t)) (-x)) := by
  -- Proof comment: rewrite the inverse Fourier transform in the definition as a Fourier transform
  -- evaluated at `-x`.
  ext x
  rw [charFunInversionDensity, Real.fourierInv_eq_fourier_neg]

/-- An integrable inverse-Fourier density defines a finite Lebesgue density measure via
`ENNReal.ofReal`. -/
private lemma isFiniteMeasure_withDensity_charFunInversionDensity
    (h_int : Integrable (charFunInversionDensity μ)) :
    IsFiniteMeasure (volume.withDensity (ENNReal.ofReal ∘ charFunInversionDensity μ)) := by
  -- Proof comment: the total mass of the `withDensity` measure is the `ofReal`-lintegral of the
  -- candidate density, which is finite for every integrable real-valued function.
  simpa [Function.comp_def] using
    (MeasureTheory.isFiniteMeasure_withDensity_ofReal
      (μ := volume) (f := charFunInversionDensity μ) h_int.hasFiniteIntegral)

/-- The explicit Gaussian smoothing sequence converges pointwise to
the inverse Fourier transform of the rescaled characteristic function. -/
private lemma gaussianSmoothedDensitySeq_tendsto_fourierInv
    [IsProbabilityMeasure μ] (hφ : Integrable (charFun μ) volume) (x : ℝ) :
    Tendsto
      (fun n : ℕ ↦
        ((gaussianSmoothedDensity μ ⟨((n : ℝ) + 1)⁻¹, by positivity⟩ x).toReal : ℂ))
      atTop
      (𝓝 ((𝓕⁻ fun s : ℝ ↦ charFun μ (-2 * Real.pi * s)) x)) := by
  let g : ℝ → ℂ := fun s ↦ charFun μ (-2 * Real.pi * s)
  let modulated : ℝ → ℂ :=
    fun s ↦ Complex.exp (↑(2 * Real.pi * inner ℝ s x) * Complex.I) * g s
  let εn : ℕ → ℝ≥0 := fun n ↦ ⟨((n : ℝ) + 1)⁻¹, by positivity⟩
  let cn : ℕ → ℝ := fun n ↦ (2 * Real.pi ^ 2 * (εn n : ℝ))⁻¹
  have hmodulated : Integrable modulated := by
    have hg : Integrable g := by
      simpa [g] using integrable_scaledCharFun (μ := μ) hφ
    refine Integrable.mono' hg.norm ?_ ?_
    · -- Proof comment: the oscillatory factor is measurable, so the modulated function is too.
      fun_prop
    · -- Proof comment: the modulation has unit norm, so it does not change the `L¹` majorant.
      filter_upwards with s
      simp [modulated, g, Complex.norm_exp]
  have hcn_inv (n : ℕ) : (cn n)⁻¹ = 2 * Real.pi ^ 2 * (εn n : ℝ) := by
    simp [cn]
  have hcn : Tendsto cn atTop atTop := by
    -- Proof comment: after rewriting, the Gaussian parameter grows linearly like `(n + 1)/(2π²)`.
    have hbase : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      by
        simpa [add_comm] using
          (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    have hcn_def : cn = fun n : ℕ ↦ (2 * Real.pi ^ 2 : ℝ)⁻¹ * ((n : ℝ) + 1) := by
      funext n
      have htwoPiSq : (2 * Real.pi ^ 2 : ℝ) ≠ 0 := by
        positivity
      have hn : ((n : ℝ) + 1) ≠ 0 := by
        positivity
      change (2 * Real.pi ^ 2 * ((n : ℝ) + 1)⁻¹)⁻¹ =
        (2 * Real.pi ^ 2)⁻¹ * ((n : ℝ) + 1)
      field_simp [htwoPiSq, hn]
    rw [hcn_def]
    exact hbase.const_mul_atTop (by positivity : 0 < (2 * Real.pi ^ 2 : ℝ)⁻¹)
  have hgauss :
      Tendsto
        (fun n : ℕ ↦ ∫ s, Complex.exp (-(cn n)⁻¹ * ‖s‖ ^ 2) • modulated s)
        atTop
        (𝓝 (∫ s, modulated s)) :=
    (Real.tendsto_integral_cexp_sq_smul hmodulated).comp hcn
  convert hgauss using 1
  · ext n
    have hεn : εn n ≠ 0 := by
      have hεn_pos : 0 < (εn n : ℝ) := by
        change 0 < ((n : ℝ) + 1)⁻¹
        positivity
      exact ne_of_gt hεn_pos
    have hfourier :=
      congrFun
        (gaussianSmoothedDensityToComplex_eq_fourierInv_dampedScaledCharFun (μ := μ) hεn) x
    rw [Real.fourierInv_eq'] at hfourier
    calc
      ((gaussianSmoothedDensity μ (εn n) x).toReal : ℂ)
          = ∫ s,
              Complex.exp (↑(2 * Real.pi * inner ℝ s x) * Complex.I) *
                (charFun μ (-2 * Real.pi * s) *
                  Complex.exp (-((2 * Real.pi ^ 2 * ((εn n : ℝ))) * s ^ 2))) := by
              simpa [smul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using hfourier
      _ = ∫ s, Complex.exp (-(cn n)⁻¹ * ‖s‖ ^ 2) • modulated s := by
            congr with s
            have hexp :
                Complex.exp (-((2 * Real.pi ^ 2 * (εn n : ℝ)) * s ^ 2)) =
                  Complex.exp (-(cn n)⁻¹ * ‖s‖ ^ 2) := by
              have hsq : (((|s| : ℝ) : ℂ) ^ 2) = (s : ℂ) ^ 2 := by
                exact_mod_cast (sq_abs s)
              rw [Real.norm_eq_abs]
              rw [hcn_inv n, hsq]
              congr 1
              norm_num
            rw [hexp]
            simp [modulated, g, smul_eq_mul, mul_left_comm, mul_comm]
  · -- Proof comment: the limit integral is exactly the inverse Fourier transform of `g`.
    rw [Real.fourierInv_eq']
    simp [modulated, g, smul_eq_mul, mul_left_comm, mul_comm]

/-- For a probability measure with integrable characteristic function, complexifying the
inverse-Fourier density recovers the inverse transform of the rescaled characteristic function. -/
lemma ofReal_charFunInversionDensity_eq_fourierInv
    [IsProbabilityMeasure μ] (hφ : Integrable (charFun μ) volume) :
    (fun x : ℝ ↦ ((charFunInversionDensity μ x : ℝ) : ℂ)) =
      𝓕⁻ (fun s : ℝ ↦ charFun μ (-2 * Real.pi * s)) := by
  ext x
  have hseq :=
    gaussianSmoothedDensitySeq_tendsto_fourierInv (μ := μ) hφ x
  have him :
      Tendsto
        (fun n : ℕ ↦
          Complex.im
            (((gaussianSmoothedDensity μ ⟨((n : ℝ) + 1)⁻¹, by positivity⟩ x).toReal : ℂ)))
        atTop
        (𝓝 (Complex.im ((𝓕⁻ fun s : ℝ ↦ charFun μ (-2 * Real.pi * s)) x))) :=
    Complex.continuous_im.continuousAt.tendsto.comp hseq
  have him_zero :
      Complex.im ((𝓕⁻ fun s : ℝ ↦ charFun μ (-2 * Real.pi * s)) x) = 0 := by
    -- Proof comment: every Gaussian-smoothed term is real-valued, so the limit has zero
    -- imaginary part as well.
    have hzero :
        Tendsto
          (fun _ : ℕ ↦ (0 : ℝ))
          atTop
          (𝓝 (Complex.im ((𝓕⁻ fun s : ℝ ↦ charFun μ (-2 * Real.pi * s)) x))) := by
      refine him.congr' ?_
      exact Filter.Eventually.of_forall fun n ↦ by simp
    exact tendsto_nhds_unique hzero tendsto_const_nhds
  have hcharNeg :
      (fun s : ℝ ↦ (starRingEnd ℂ) (charFun μ (2 * Real.pi * s))) =
        fun s : ℝ ↦ charFun μ (-2 * Real.pi * s) := by
    funext s
    calc
      (starRingEnd ℂ) (charFun μ (2 * Real.pi * s))
          = charFun μ (-(2 * Real.pi * s)) := by
              exact (MeasureTheory.charFun_neg (μ := μ) (2 * Real.pi * s)).symm
      _ = charFun μ (-2 * Real.pi * s) := by
          congr 1
          ring
  refine Complex.ext ?_ ?_
  · -- Proof comment: the real parts match by definition of `charFunInversionDensity`.
    simp [charFunInversionDensity]
  · -- Proof comment: the left-hand side is real, and the right-hand side has just been shown to
    -- be real as well.
    simpa [hcharNeg] using him_zero.symm

/-- For a probability measure with integrable characteristic function, the inverse-Fourier
density is pointwise nonnegative and integrable. -/
lemma charFunInversionDensity_nonneg_integrable
    [IsProbabilityMeasure μ] (hφ : Integrable (charFun μ) volume) :
    (∀ x : ℝ, 0 ≤ charFunInversionDensity μ x) ∧ Integrable (charFunInversionDensity μ) := by
  let εn : ℕ → ℝ≥0 := fun n ↦ ⟨((n : ℝ) + 1)⁻¹, by positivity⟩
  let fSeq : ℕ → ℝ → ℝ := fun n x ↦ (gaussianSmoothedDensity μ (εn n) x).toReal
  have hPointwise :
      ∀ x : ℝ, Tendsto (fun n : ℕ ↦ fSeq n x) atTop (𝓝 (charFunInversionDensity μ x)) := by
    intro x
    -- Proof comment: take real parts in the complex Gaussian approximation limit.
    exact Complex.continuous_re.continuousAt.tendsto.comp
      (gaussianSmoothedDensitySeq_tendsto_fourierInv (μ := μ) hφ x)
  have hNonneg : ∀ x : ℝ, 0 ≤ charFunInversionDensity μ x := by
    intro x
    -- Proof comment: each Gaussian-smoothed density is nonnegative, and `[0, ∞)` is closed.
    refine isClosed_Ici.mem_of_tendsto (hPointwise x) ?_
    exact Filter.Eventually.of_forall fun n ↦ by
      simp [fSeq]
  have hfSeqInt : ∀ n : ℕ, Integrable (fSeq n) := by
    intro n
    have hεn : εn n ≠ 0 := by
      have hεn_pos : 0 < (εn n : ℝ) := by
        change 0 < ((n : ℝ) + 1)⁻¹
        positivity
      exact ne_of_gt hεn_pos
    -- Proof comment: each Gaussian smoothing already has an `L¹` real-valued density.
    simpa [fSeq, εn] using integrable_gaussianSmoothedDensityToReal (μ := μ) hεn
  have hfSeqNonneg : ∀ n : ℕ, 0 ≤ᵐ[volume] fSeq n := by
    intro n
    exact Filter.Eventually.of_forall fun x ↦ by
      simp [fSeq]
  have hPointwiseAe :
      ∀ᵐ x ∂volume, Tendsto (fun n : ℕ ↦ fSeq n x) atTop (𝓝 (charFunInversionDensity μ x)) :=
    Filter.Eventually.of_forall hPointwise
  have hIntegralEqOne : ∀ n : ℕ, ∫ x, fSeq n x = 1 := by
    intro n
    have hεn : εn n ≠ 0 := by
      have hεn_pos : 0 < (εn n : ℝ) := by
        change 0 < ((n : ℝ) + 1)⁻¹
        positivity
      exact ne_of_gt hεn_pos
    have hmeas : AEMeasurable (gaussianSmoothedDensity μ (εn n)) := by
      exact (measurable_gaussianSmoothedDensity (μ := μ) (ε := εn n)).aemeasurable
    have htop :
        ∀ᵐ x ∂volume, gaussianSmoothedDensity μ (εn n) x < ∞ :=
      Filter.Eventually.of_forall fun x ↦ gaussianSmoothedDensity_lt_top (μ := μ) hεn x
    -- Proof comment: the real integral of each smoothed density is the total mass of the
    -- smoothed probability law, namely `1`.
    calc
      ∫ x, fSeq n x = (∫⁻ x, gaussianSmoothedDensity μ (εn n) x ∂volume).toReal := by
        simp [fSeq, MeasureTheory.integral_toReal hmeas htop]
      _ = 1 := by
        rw [lintegral_gaussianSmoothedDensity_eq_one (μ := μ) hεn]
        norm_num
  have hIntegralTendsto :
      Tendsto (fun n : ℕ ↦ ∫ x, fSeq n x) atTop (𝓝 (1 : ℝ)) := by
    -- Proof comment: the smoothed densities all have mass `1`, so their integrals are constant.
    refine Tendsto.congr' ?_ tendsto_const_nhds
    exact Filter.Eventually.of_forall fun n ↦ (hIntegralEqOne n).symm
  have hAestrong :
      AEStronglyMeasurable (charFunInversionDensity μ) volume :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun n ↦ (hfSeqInt n).aestronglyMeasurable) hPointwiseAe
  have hLintegralNeTop :
      ∫⁻ x, ENNReal.ofReal (charFunInversionDensity μ x) ∂volume ≠ ⊤ :=
    lintegral_ofReal_limit_ne_top hfSeqInt hfSeqNonneg hPointwiseAe hIntegralTendsto
  have hIntegrable : Integrable (charFunInversionDensity μ) := by
    -- Proof comment: Fatou upgrades the pointwise limit of the mass-one Gaussian densities to a
    -- genuine `L¹` density.
    exact
      (lintegral_ofReal_ne_top_iff_integrable hAestrong
        (Filter.Eventually.of_forall hNonneg)).1 hLintegralNeTop
  exact ⟨hNonneg, hIntegrable⟩

-- Proof sketch: first compute the inverse-Fourier density for the Gaussian mollifiers
-- `gaussianReal 0 ε`; then identify the densities of `μ ∗ gaussianReal 0 ε` by Fourier inversion
-- and pass to the limit as `ε → 0`.
/-- A real probability measure with integrable characteristic function equals the Lebesgue
measure weighted by its inverse-Fourier density, and hence is absolutely continuous. -/
theorem Measure.eq_withDensity_of_integrable_charFun
    [IsProbabilityMeasure μ] (hφ : Integrable (charFun μ) volume) :
    μ = volume.withDensity (ENNReal.ofReal ∘ charFunInversionDensity μ) := by
  let g : ℝ → ℂ := fun s ↦ charFun μ (-2 * Real.pi * s)
  rcases charFunInversionDensity_nonneg_integrable (μ := μ) hφ with ⟨hNonneg, hInt⟩
  have hFinite : IsFiniteMeasure (volume.withDensity (ENNReal.ofReal ∘ charFunInversionDensity μ)) :=
    isFiniteMeasure_withDensity_charFunInversionDensity (μ := μ) hInt
  have hgConj :
      g = fun s : ℝ ↦ (starRingEnd ℂ) (charFun μ (2 * Real.pi * s)) := by
    funext s
    dsimp [g]
    calc
      charFun μ (-2 * Real.pi * s) = charFun μ (-(2 * Real.pi * s)) := by
        congr 1
        ring
      _ = (starRingEnd ℂ) (charFun μ (2 * Real.pi * s)) := by
          exact MeasureTheory.charFun_neg (μ := μ) (2 * Real.pi * s)
  have hgCont : Continuous g := by
    -- Proof comment: the rescaled characteristic function inherits continuity from `charFun μ`.
    have hscale : Continuous (fun s : ℝ ↦ 2 * Real.pi * s) := by
      continuity
    rw [hgConj]
    exact Continuous.star <| (MeasureTheory.continuous_charFun (μ := μ)).comp hscale
  have hgInt : Integrable g := by
    -- Proof comment: the Fourier-side input is the fixed rescaling of the integrable
    -- characteristic function.
    simpa [g] using integrable_scaledCharFun (μ := μ) hφ
  have hFourierg :
      𝓕 g = fun x : ℝ ↦ ((charFunInversionDensity μ (-x) : ℝ) : ℂ) := by
    ext x
    have hInv :=
      congrFun (ofReal_charFunInversionDensity_eq_fourierInv (μ := μ) hφ) (-x)
    rw [Real.fourierInv_eq_fourier_neg] at hInv
    rw [hgConj]
    simpa using hInv.symm
  have hFourierInt : Integrable (𝓕 g) := by
    rw [hFourierg]
    have hOfRealNeg :
        Integrable (fun x : ℝ ↦ ((charFunInversionDensity μ (-x) : ℝ) : ℂ)) := by
      exact hInt.comp_neg.ofReal
    simpa using hOfRealNeg
  -- Proof comment: compare the two finite measures by their characteristic functions, then use
  -- Fourier inversion on the rescaled characteristic function `g`.
  refine @Measure.ext_of_charFun ℝ _ μ _ _ _ _ _ _ inferInstance hFinite ?_
  funext t
  rw [charFun_withDensity_ofReal_eq_fourier hNonneg hInt]
  rw [ofReal_charFunInversionDensity_eq_fourierInv (μ := μ) hφ]
  have hFourierInv := Continuous.fourier_fourierInv_eq hgCont hgInt hFourierInt
  simpa [g, mul_assoc, mul_left_comm, mul_comm, div_eq_mul_inv] using
    (congrFun hFourierInv (-(2 * Real.pi)⁻¹ * t)).symm

-- Proof sketch: apply dominated convergence to the oscillatory integral defining
-- `charFunInversionDensity μ`, using the `L¹` majorant `t ↦ ‖charFun μ t‖`.
/-- The inverse-Fourier density attached to an integrable characteristic function is continuous. -/
theorem charFunInversionDensity_continuous
    (hφ : Integrable (charFun μ) volume) :
    Continuous (charFunInversionDensity μ) := by
  -- Rewrite the inverse transform as an ordinary Fourier transform of a rescaled
  -- characteristic function so the standard continuity theorem applies.
  let g : ℝ → ℂ := fun t ↦ charFun μ (-2 * Real.pi * t)
  have hscaled : Integrable g := by
    simpa [g] using integrable_scaledCharFun μ hφ
  have hfourier : Continuous (𝓕 g) := by
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hscaled
  -- Taking real parts preserves continuity and matches the definition of
  -- `charFunInversionDensity μ` after simplifying the sign change in `𝓕⁻`.
  have hrepr := charFunInversionDensity_eq_re_fourier μ
  rw [hrepr]
  exact Complex.continuous_re.comp (hfourier.comp continuous_neg)

-- Proof sketch: bound the oscillatory integral uniformly by the `L¹` norm of the characteristic
-- function.
/-- The inverse-Fourier density is pointwise bounded by the `L¹` norm of the characteristic
function. -/
theorem norm_charFunInversionDensity_le_integral_norm
    (hφ : Integrable (charFun μ) volume) (x : ℝ) :
    ‖charFunInversionDensity μ x‖ ≤ ∫ t, ‖charFun μ t‖ := by
  let g : ℝ → ℂ := fun t ↦ charFun μ (-2 * Real.pi * t)
  have hgInt : Integrable g := by
    simpa [g] using integrable_scaledCharFun μ hφ
  rw [charFunInversionDensity_eq_re_fourier]
  -- Proof comment: first bound the real part by the complex norm of the Fourier transform.
  refine (RCLike.norm_re_le_norm ((𝓕 g) (-x))).trans ?_
  calc
    ‖𝓕 g (-x)‖ ≤ ∫ t, ‖g t‖ := by
      -- Proof comment: the Fourier transform is uniformly bounded by the `L¹` norm of its input.
      rw [Real.fourier_eq]
      refine (norm_integral_le_integral_norm
        (f := fun t : ℝ ↦ Real.fourierChar (-inner ℝ t (-x)) • g t)).trans ?_
      have hnorm :
          (fun t : ℝ ↦ ‖Real.fourierChar (-inner ℝ t (-x)) • g t‖) = fun t : ℝ ↦ ‖g t‖ := by
        funext t
        simp [Circle.norm_smul]
      rw [hnorm]
    _ = |(-2 * Real.pi : ℝ)⁻¹| * ∫ t, ‖charFun μ t‖ := by
      -- Proof comment: rescaling the frequency variable contributes the Jacobian factor
      -- `|(-2π)⁻¹|`.
      change (∫ t, ‖charFun μ (-2 * Real.pi * t)‖) =
        |(-2 * Real.pi : ℝ)⁻¹| * ∫ t, ‖charFun μ t‖
      simpa using
        (MeasureTheory.Measure.integral_comp_mul_left
          (fun t : ℝ ↦ ‖charFun μ t‖) (-2 * Real.pi))
    _ ≤ ∫ t, ‖charFun μ t‖ := by
      -- Proof comment: the Jacobian factor is at most `1`, so the rescaled `L¹` norm is bounded
      -- by the original one.
      have hcoeff : |(-2 * Real.pi : ℝ)⁻¹| ≤ 1 := by
        have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by
          linarith [Real.pi_gt_three]
        have hinv : (2 * Real.pi : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h2pi
        simpa [abs_inv, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          abs_of_pos Real.pi_pos] using hinv
      have hnonneg : 0 ≤ ∫ t, ‖charFun μ t‖ := by
        exact integral_nonneg fun t ↦ norm_nonneg _
      simpa using mul_le_mul_of_nonneg_right hcoeff hnonneg

-- Proof sketch: apply `norm_charFunInversionDensity_le_integral_norm` uniformly in `x`.
/-- The inverse-Fourier density attached to an integrable characteristic function is bounded. -/
theorem charFunInversionDensity_bounded
    (hφ : Integrable (charFun μ) volume) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, ‖charFunInversionDensity μ x‖ ≤ C := by
  refine ⟨∫ t, ‖charFun μ t‖, ?_, ?_⟩
  · -- Proof comment: the `L¹` norm of the characteristic function is nonnegative.
    exact integral_nonneg fun t ↦ norm_nonneg _
  · -- Proof comment: reuse the pointwise norm estimate with a constant independent of `x`.
    intro x
    exact norm_charFunInversionDensity_le_integral_norm (μ := μ) hφ x

end MeasureTheory

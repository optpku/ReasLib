module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Integral.Bochner.Set

public section

noncomputable section

open scoped FourierTransform

namespace FourierApproximation

/-- The negative-phase Fourier kernel on the real line is `exp(-2π i x ξ)`. -/
@[expose] def truncatedKernel (ξ x : ℝ) : ℂ :=
  Complex.exp (↑(-2 * Real.pi * x * ξ) * Complex.I)

/-- The real-line Fourier kernel has unit modulus at every position and frequency. -/
lemma norm_truncatedKernel (ξ x : ℝ) : ‖truncatedKernel ξ x‖ = 1 := by
  -- Rewrite the kernel to the standard `exp (t * I)` form and use the unit-modulus formula.
  rw [truncatedKernel]
  exact Complex.norm_exp_ofReal_mul_I (-2 * Real.pi * x * ξ)

/-- For an integrable signal, the Fourier transform at any real frequency is the sum of the
kernel integrals over `[0, T]` and its complement, for every real `T`. -/
lemma fourier_eq_windowIntegral_add_tail
    (f : ℝ → ℂ) (hf : MeasureTheory.Integrable f) (ξ T : ℝ) :
    𝓕 f ξ =
      (∫ x in Set.Icc (0 : ℝ) T, truncatedKernel ξ x • f x) +
        ∫ x in (Set.Icc (0 : ℝ) T)ᶜ, truncatedKernel ξ x • f x := by
  have hcont : Continuous (fun x : ℝ ↦ truncatedKernel ξ x) := by
    -- The sampled kernel is a smooth exponential in the real variable.
    unfold truncatedKernel
    fun_prop
  have hkernelIntegrable :
      MeasureTheory.Integrable (fun x : ℝ ↦ truncatedKernel ξ x • f x) := by
    -- The Fourier kernel is bounded by `1`, so multiplying by it preserves integrability.
    refine hf.bdd_smul 1 hcont.aestronglyMeasurable ?_
    filter_upwards with x
    simp [norm_truncatedKernel]
  -- Rewrite the Fourier transform into the kernel integral and split the domain into the
  -- truncation window and its complement.
  calc
    𝓕 f ξ = ∫ x : ℝ, truncatedKernel ξ x • f x := by
      exact Real.fourier_real_eq_integral_exp_smul f ξ
    _ =
        (∫ x in Set.Icc (0 : ℝ) T, truncatedKernel ξ x • f x) +
          ∫ x in (Set.Icc (0 : ℝ) T)ᶜ, truncatedKernel ξ x • f x := by
            symm
            exact MeasureTheory.integral_add_compl
              (s := Set.Icc (0 : ℝ) T) measurableSet_Icc hkernelIntegrable

/-- If a signal is integrable with respect to volume restricted to `s`, the norm of its kernel
integral over `s` is bounded by the integral of its pointwise norm over `s`. -/
lemma norm_windowIntegral_truncatedKernel_le
    (f : ℝ → ℂ) {s : Set ℝ} (hf : MeasureTheory.IntegrableOn f s) (ξ : ℝ) :
    ‖∫ x in s, truncatedKernel ξ x • f x‖ ≤ ∫ x in s, ‖f x‖ := by
  refine MeasureTheory.norm_integral_le_of_norm_le (MeasureTheory.Integrable.norm hf) ?_
  filter_upwards with x
  simp [norm_truncatedKernel]

end FourierApproximation

end

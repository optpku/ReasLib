/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Fourier.Window
public import ReasLib.Analysis.Fourier.Matrix

/-!
# Uniform-grid quadrature for the Fourier transform

Sampling at `j * h` and evaluating at frequencies `i / (n * h)` turns the
left-endpoint quadrature on `[0, n * h]` into the unnormalized DFT of the
sampled signal multiplied by `h`.

For an integrable signal and positive mesh width, the error relative to the
continuous Fourier transform is bounded by the quadrature discrepancy on
the window plus the integral of the signal norm outside the window.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 5.
-/

public section

noncomputable section

open scoped BigOperators FourierTransform

namespace FourierApproximation

/-- The spatial sample of index `j` on the uniform grid is `(j : ℝ) * h`. -/
@[expose] def samplePoint (h : ℝ) (j : ℕ) : ℝ :=
  ((j : ℕ) : ℝ) * h

/-- The reciprocal grid frequency of index `i` is `(i : ℝ) / (n * h)`. -/
@[expose] def sampleFrequency (n : ℕ) [NeZero n] (h : ℝ) (i : Fin n) : ℝ :=
  ((i : ℕ) : ℝ) / (n * h)

/-- The uniform-grid Fourier quadrature sums the kernel-weighted samples multiplied by `h`.
For positive `h`, the samples are the left endpoints of the mesh on `[0, n * h]`. -/
@[expose] def truncatedQuadrature (n : ℕ) [NeZero n] (h : ℝ) (f : ℝ → ℂ) (i : Fin n) : ℂ :=
  ∑ j : Fin n,
    (h : ℂ) * truncatedKernel (sampleFrequency n h i) (samplePoint h j) * f (samplePoint h j)

/-- Multiplying the sampled Fourier kernel by the mesh width gives the mesh-scaled negative DFT
phase. The identity also holds at zero mesh width, when both scaled phases vanish. -/
lemma scaledSampleKernel_eq_dftPhase
    (n : ℕ) [NeZero n] (h : ℝ) (i j : Fin n) :
    (h : ℂ) * truncatedKernel (sampleFrequency n h i) (samplePoint h j) =
      (h : ℂ) * Complex.exp (-Complex.I * 2 * Real.pi * (((i : ℕ) * (j : ℕ) : ℂ) / n)) := by
  by_cases h0 : h = 0
  · -- When `h = 0`, the outer prefactor makes both sides vanish.
    simp [h0, truncatedKernel]
  · have hn : (n : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.pos_of_neZero n).ne'
    have hnh : (n : ℝ) * h ≠ 0 := mul_ne_zero hn h0
    have hphase :
        -2 * Real.pi * samplePoint h j * sampleFrequency n h i =
          -2 * Real.pi * (((i : ℕ) * (j : ℕ) : ℝ) / n) := by
      -- The sampled location/frequency pair collapses to the discrete phase `ij / n`.
      dsimp [samplePoint, sampleFrequency]
      field_simp [hnh, hn]
    have hcast :
        ((((i : ℕ) * (j : ℕ) : ℝ) / n : ℝ) : ℂ) =
          (((i : ℕ) * (j : ℕ) : ℂ) / n) := by
      norm_num [Nat.cast_mul, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
    -- Replace the sampled real exponent by the discrete complex phase.
    rw [truncatedKernel]
    congr 1
    congr 1
    calc
      (((-2 * Real.pi * samplePoint h j * sampleFrequency n h i : ℝ) : ℂ) * Complex.I)
          = (((-2 * Real.pi * (((i : ℕ) * (j : ℕ) : ℝ) / n) : ℝ) : ℂ) * Complex.I) := by
              rw [hphase]
      _ = (((-2 * Real.pi : ℝ) : ℂ) * (((i : ℕ) * (j : ℕ) : ℂ) / n)) * Complex.I := by
            simp [Complex.ofReal_mul, hcast, mul_assoc]
      _ = (-(2 * Real.pi : ℂ) * (((i : ℕ) * (j : ℕ) : ℂ) / n)) * Complex.I := by
            simp
      _ = -Complex.I * 2 * Real.pi * (((i : ℕ) * (j : ℕ) : ℂ) / n) := by
            ring

/-- A coordinate of the unnormalized DFT of the sampled signal, multiplied by the mesh width,
equals the Fourier quadrature sum at the corresponding reciprocal grid frequency. For positive
mesh width, this is left-endpoint quadrature on `[0, n * h]`. -/
theorem scaledDFT_eq_truncatedQuadrature
    (n : ℕ) [NeZero n] (h : ℝ) (f : ℝ → ℂ) (i : Fin n) :
    (h : ℂ) * Matrix.unnormalizedDFT n (fun j ↦ f (samplePoint h j)) i = truncatedQuadrature n h f i := by
  have hdft :
      Matrix.unnormalizedDFT n (fun j ↦ f (samplePoint h j)) i =
        ∑ j : Fin n,
          f (samplePoint h j) *
            Complex.exp (-Complex.I * 2 * Real.pi * (((i : ℕ) * (j : ℕ) : ℂ) / n)) := by
    exact Matrix.unnormalizedDFT_apply_exp n (fun j ↦ f (samplePoint h j)) i
  rw [hdft]
  rw [truncatedQuadrature, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc
    (h : ℂ) *
        (f (samplePoint h j) *
          Complex.exp (-Complex.I * 2 * Real.pi * (((i : ℕ) * (j : ℕ) : ℂ) / n)))
      =
        ((h : ℂ) *
          Complex.exp (-Complex.I * 2 * Real.pi * (((i : ℕ) * (j : ℕ) : ℂ) / n))) *
          f (samplePoint h j) := by
            ring
    _ =
        ((h : ℂ) * truncatedKernel (sampleFrequency n h i) (samplePoint h j)) *
          f (samplePoint h j) := by
            rw [← scaledSampleKernel_eq_dftPhase]
    _ =
        (h : ℂ) * truncatedKernel (sampleFrequency n h i) (samplePoint h j) *
          f (samplePoint h j) := rfl

/-- For positive mesh width and an integrable signal, the difference between a mesh-scaled DFT
coordinate and the Fourier transform at its reciprocal grid frequency is bounded in norm by
the quadrature discrepancy on `[0, n * h]` plus the integral of the signal norm outside it. -/
theorem norm_scaledDFT_sub_fourier_le
    (n : ℕ) [NeZero n] (h : ℝ) (_hh : 0 < h) (f : ℝ → ℂ)
    (hf : MeasureTheory.Integrable f) (i : Fin n) :
    ‖(h : ℂ) * Matrix.unnormalizedDFT n (fun j ↦ f (samplePoint h j)) i - 𝓕 f (sampleFrequency n h i)‖ ≤
      ‖truncatedQuadrature n h f i -
        ∫ x in Set.Icc (0 : ℝ) (n * h),
          truncatedKernel (sampleFrequency n h i) x • f x‖ +
      ∫ x in (Set.Icc (0 : ℝ) (n * h))ᶜ, ‖f x‖ := by
  have htail :
      ‖∫ x in (Set.Icc (0 : ℝ) (n * h))ᶜ,
          truncatedKernel (sampleFrequency n h i) x • f x‖ ≤
        ∫ x in (Set.Icc (0 : ℝ) (n * h))ᶜ, ‖f x‖ := by
    -- Control the complement integral by the `L¹` tail of `f`.
    simpa using
      norm_windowIntegral_truncatedKernel_le
        (f := f) (s := (Set.Icc (0 : ℝ) (n * h))ᶜ) hf.integrableOn (sampleFrequency n h i)
  calc
    ‖(h : ℂ) * Matrix.unnormalizedDFT n (fun j ↦ f (samplePoint h j)) i - 𝓕 f (sampleFrequency n h i)‖
      = ‖truncatedQuadrature n h f i - 𝓕 f (sampleFrequency n h i)‖ := by
          rw [scaledDFT_eq_truncatedQuadrature]
    _ =
        ‖truncatedQuadrature n h f i -
            ((∫ x in Set.Icc (0 : ℝ) (n * h),
                truncatedKernel (sampleFrequency n h i) x • f x) +
              ∫ x in (Set.Icc (0 : ℝ) (n * h))ᶜ,
                truncatedKernel (sampleFrequency n h i) x • f x)‖ := by
            exact congrArg
              (fun z : ℂ ↦ ‖truncatedQuadrature n h f i - z‖)
              (fourier_eq_windowIntegral_add_tail
                (f := f) hf (sampleFrequency n h i) (n * h))
    _ =
        ‖(truncatedQuadrature n h f i -
              ∫ x in Set.Icc (0 : ℝ) (n * h),
                truncatedKernel (sampleFrequency n h i) x • f x) -
            ∫ x in (Set.Icc (0 : ℝ) (n * h))ᶜ,
              truncatedKernel (sampleFrequency n h i) x • f x‖ := by
            congr 1
            ring
    -- A single triangle inequality plus the tail estimate finishes the bound.
    _
      ≤
        ‖truncatedQuadrature n h f i -
            ∫ x in Set.Icc (0 : ℝ) (n * h), truncatedKernel (sampleFrequency n h i) x • f x‖ +
          ‖∫ x in (Set.Icc (0 : ℝ) (n * h))ᶜ,
              truncatedKernel (sampleFrequency n h i) x • f x‖ := by
                exact norm_sub_le _ _
    _ ≤
        ‖truncatedQuadrature n h f i -
            ∫ x in Set.Icc (0 : ℝ) (n * h), truncatedKernel (sampleFrequency n h i) x • f x‖ +
          ∫ x in (Set.Icc (0 : ℝ) (n * h))ᶜ, ‖f x‖ := by
            simpa [add_comm, add_left_comm, add_assoc] using
              add_le_add_left htail
                ‖truncatedQuadrature n h f i -
                    ∫ x in Set.Icc (0 : ℝ) (n * h),
                      truncatedKernel (sampleFrequency n h i) x • f x‖

end FourierApproximation

end

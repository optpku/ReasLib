/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Fredholm blur and midpoint quadrature

The first-kind blur operator on the unit interval integrates the input
against a kernel depending on the difference between evaluation and
integration coordinates. For a Gaussian kernel, sampling at pairs of
uniform grid midpoints and multiplying by the grid spacing gives the
entries of the discrete blur matrix.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 1.
-/

public section

open scoped Interval

noncomputable section

namespace Fredholm1D

/-- The one-dimensional Fredholm first-kind blur operator on `[0, 1]`
with difference kernel `k (x - t)`. -/
@[expose] def operator (k f : ℝ → ℝ) : ℝ → ℝ :=
  fun x ↦ ∫ t in (0 : ℝ)..1, k (x - t) * f t

/-- Pointwise formula for `Fredholm1D.operator`. -/
theorem operator_apply (k f : ℝ → ℝ) (x : ℝ) :
    operator k f x = ∫ t in (0 : ℝ)..1, k (x - t) * f t := rfl

/-- The Gaussian blur kernel with independent amplitude `C` and width parameter `γ`. -/
@[expose] def gaussianKernel (C γ : ℝ) : ℝ → ℝ :=
  fun x ↦ C * Real.exp (-(x ^ 2) / (2 * γ ^ 2))

/-- Pointwise formula for `Fredholm1D.gaussianKernel`. -/
theorem gaussianKernel_apply (C γ x : ℝ) :
    gaussianKernel C γ x = C * Real.exp (-(x ^ 2) / (2 * γ ^ 2)) := rfl

/-- The Gaussian kernel is even in its displacement. -/
theorem gaussianKernel_neg (C γ s : ℝ) : gaussianKernel C γ (-s) = gaussianKernel C γ s := by
  rw [gaussianKernel_apply, gaussianKernel_apply, neg_sq]

/-- The Gaussian kernel with amplitude `C` is uniformly bounded in norm by `|C|`. -/
theorem norm_gaussianKernel_le (C γ x : ℝ) : ‖gaussianKernel C γ x‖ ≤ |C| := by
  rw [gaussianKernel_apply, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  have hexp : Real.exp (-(x ^ 2) / (2 * γ ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg x)) (mul_nonneg (by norm_num) (sq_nonneg γ)))
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp (abs_nonneg C)

/-- The midpoint-quadrature matrix for Gaussian blur on `[0, 1]`,
with each sampled kernel value weighted by the grid spacing `1 / n`. -/
@[expose] def midpointMatrix (n : ℕ) (C γ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦
    let h : ℝ := 1 / n
    h * C * Real.exp (-((((((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) * h) ^ 2) / (2 * γ ^ 2)))

/-- Entrywise formula for `Fredholm1D.midpointMatrix`. -/
theorem midpointMatrix_apply (n : ℕ) (C γ : ℝ) (i j : Fin n) :
    midpointMatrix n C γ i j =
      let h : ℝ := 1 / n
      h * C * Real.exp (-((((((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) * h) ^ 2) / (2 * γ ^ 2))) := rfl

/-- Sampling the Gaussian difference kernel at pairs of uniform grid midpoints on
`[0, 1]` and weighting each sample by the spacing `1 / n` gives `midpointMatrix n C γ`. -/
theorem gaussianMidpointQuadrature_eq_midpointMatrix
    (n : ℕ) (C γ : ℝ) :
    ((fun i j : Fin n ↦
        let h : ℝ := 1 / n
        let x : Fin n → ℝ := fun a ↦ (((a : ℕ) : ℝ) + (1 / 2 : ℝ)) * h
        h * gaussianKernel C γ (x i - x j)) : Matrix (Fin n) (Fin n) ℝ) =
      midpointMatrix n C γ := by
  apply Matrix.ext
  intro i j
  have hsub :
      (((i : ℕ) : ℝ) + 1 / 2) * (1 / (n : ℝ)) -
          (((j : ℕ) : ℝ) + 1 / 2) * (1 / (n : ℝ)) =
        (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) * (1 / (n : ℝ)) := by
    ring
  simp only [midpointMatrix_apply, gaussianKernel_apply, hsub, neg_div, mul_assoc]

end Fredholm1D

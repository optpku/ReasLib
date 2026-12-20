/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Data.PNat.Equiv

/-!
# Power-law kernel, quadrature, and moment integral

For the kernel `u^s / (1 + u^p)^j`, this module defines finite and infinite
uniform-grid quadratures and the moment integral over the positive half-line.
The quadratures sample at the step size multiplied by positive integers.
-/

public section

open scoped BigOperators
open MeasureTheory

noncomputable section

namespace KernelMoment

/-- The real power-law kernel `u ↦ u^s / (1 + u^p)^j`. -/
@[expose]
def integrand (p : ℝ) (j : ℕ) (s u : ℝ) : ℝ :=
  u ^ s / (1 + u ^ p) ^ j

/-- The pointwise formula for the real power-law kernel. -/
@[simp]
theorem integrand_def (p : ℝ) (j : ℕ) (s u : ℝ) :
    integrand p j s u = u ^ s / (1 + u ^ p) ^ j := rfl

/-- The uniform-grid quadrature with real step `h`, given by `h` times the sum of
the kernel sampled at `k * h` for `1 ≤ k ≤ n`. -/
@[expose]
def quadratureSum (p : ℝ) (j : ℕ) (s : ℝ) (n : ℕ) (h : ℝ) : ℝ :=
  h * Finset.sum (Finset.Icc 1 n) (fun k ↦ integrand p j s ((k : ℝ) * h))

/-- The finite quadrature is the step size times the sum over the grid
indices from `1` through `n`. -/
@[simp]
theorem quadratureSum_def (p : ℝ) (j : ℕ) (s : ℝ) (n : ℕ) (h : ℝ) :
    quadratureSum p j s n h =
      h * Finset.sum (Finset.Icc 1 n) (fun k ↦ integrand p j s ((k : ℝ) * h)) := rfl

/-- The totalized infinite sum of the kernel sampled at `(k + 1) * h` for
natural numbers `k`, with each term weighted by the real step `h`. -/
@[expose]
def quadratureSeries (p : ℝ) (j : ℕ) (s h : ℝ) : ℝ :=
  tsum (fun k : ℕ ↦ h * integrand p j s (((k + 1 : ℕ) : ℝ) * h))

/-- The infinite quadrature is the totalized sum of the weighted grid
samples indexed by the successor of each natural number. -/
@[simp]
theorem quadratureSeries_def (p : ℝ) (j : ℕ) (s h : ℝ) :
    quadratureSeries p j s h =
      tsum (fun k : ℕ ↦ h * integrand p j s (((k + 1 : ℕ) : ℝ) * h)) := rfl

/-- The totalized Bochner integral `∫_0^∞ u^s / (1 + u^p)^j du`, taken against
Lebesgue measure restricted to the positive real half-line. -/
@[expose]
def integral (p : ℝ) (j : ℕ) (s : ℝ) : ℝ :=
  MeasureTheory.integral (Measure.restrict volume (Set.Ioi (0 : ℝ))) (fun u ↦ integrand p j s u)

/-- The kernel moment is the Bochner integral of the kernel with respect
to Lebesgue measure restricted to the positive real half-line. -/
@[simp]
theorem integral_def (p : ℝ) (j : ℕ) (s : ℝ) :
    integral p j s =
      MeasureTheory.integral (Measure.restrict volume (Set.Ioi (0 : ℝ)))
        (fun u ↦ integrand p j s u) := rfl

/-- The uniform-grid quadrature series is the sum of the scaled kernel samples
over positive natural indices. -/
lemma quadratureSeries_eq_tsum_pnat
    (p : ℝ) (j : ℕ) (s h : ℝ) :
    KernelMoment.quadratureSeries p j s h =
      ∑' i : ℕ+, h * KernelMoment.integrand p j s ((i : ℝ) * h) := by
  -- Rewrite the `ℕ`-indexed series through the canonical `ℕ+ ≃ ℕ`
  -- equivalence before matching it with the positive singular-mode indexing.
  rw [KernelMoment.quadratureSeries_def]
  symm
  simpa using
    (Equiv.pnatEquivNat.tsum_eq
      (fun k : ℕ ↦ h * KernelMoment.integrand p j s (((k + 1 : ℕ) : ℝ) * h)))

end KernelMoment

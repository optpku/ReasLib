/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import ReasLib.Probability.Kernel.Matrix
public import ReasLib.Probability.Kernel.Period

/-!
# Biased random walk on a finite cycle

The walk moves one step forward with probability `r` and one step backward with
probability `1 - r`, adding both masses when the destinations coincide. Its lazy
variant stays put with probability `ε` and otherwise uses the original transition.

The module defines the complex transition matrices, Fourier eigenvalue formulas, the
odd-cycle convergence factor, and the piecewise second-modulus formula for the lazy
walk on an even cycle. It also states the parity characterization of aperiodicity.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 18.
-/

public section

open scoped ENNReal

noncomputable section

namespace ProbabilityTheory.CycleWalk

/-- Transition entries of the biased nearest-neighbor walk on the finite cycle `Fin N`.
The walk jumps forward with probability `r` and backward with probability `1 - r`.
When the targets coincide, as for `N = 1` or `N = 2`, the two contributions add. -/
@[expose] def transitionMatrix
    (N : ℕ) (r : Set.Ioo (0 : ℝ) 1) : Fin N → Fin N → ℝ≥0∞ :=
  fun i j ↦
    (if j = finRotate N i then ENNReal.ofReal (r : ℝ) else 0) +
      if j = (finRotate N).symm i then ENNReal.ofReal (1 - (r : ℝ)) else 0

/-- The torus walk transition matrix is the sum of the right-jump and left-jump masses on the two
adjacent torus neighbors. -/
theorem transitionMatrix_apply
    (N : ℕ) (r : Set.Ioo (0 : ℝ) 1) (i j : Fin N) :
    transitionMatrix N r i j =
      (if j = finRotate N i then ENNReal.ofReal (r : ℝ) else 0) +
        if j = (finRotate N).symm i then ENNReal.ofReal (1 - (r : ℝ)) else 0 := rfl

/-- The canonical Markov-kernel view of the asymmetric torus walk on `Fin N`. -/
@[expose] abbrev transitionKernel
    (N : ℕ) (r : Set.Ioo (0 : ℝ) 1) : Kernel (Fin N) (Fin N) :=
  discreteMatrixKernel (transitionMatrix N r)

/-- The torus walk transition matrix viewed over `ℂ` for Fourier spectral calculations. -/
@[expose] def transitionMatrixComplex
    (N : ℕ) (r : Set.Ioo (0 : ℝ) 1) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦ (transitionMatrix N r i j).toReal

/-- The complex eigenvalue attached to the Fourier mode `k` for the asymmetric torus walk. -/
@[expose] def eigenvalue
    (N : ℕ) (r : Set.Ioo (0 : ℝ) 1) (k : Fin N) : ℂ :=
  Real.cos (2 * Real.pi * (k : ℝ) / N) +
    ((2 * (r : ℝ) - 1) * Real.sin (2 * Real.pi * (k : ℝ) / N)) * Complex.I

/-- The contraction-factor formula for an odd cycle, `γ = sqrt(1 - 4 r (1-r) sin(π / N)^2)`. -/
@[expose] def convergenceFactor
    (N : ℕ) (r : Set.Ioo (0 : ℝ) 1) : ℝ :=
  Real.sqrt (1 - 4 * (r : ℝ) * (1 - (r : ℝ)) * Real.sin (Real.pi / N) ^ 2)

/-- The lazy perturbation `p_ε = (1 - ε) p + ε I` of the asymmetric torus walk. -/
@[expose] def lazyTransitionMatrix
    (N : ℕ) (r ε : Set.Ioo (0 : ℝ) 1) : Fin N → Fin N → ℝ≥0∞ :=
  fun i j ↦
    ENNReal.ofReal (1 - (ε : ℝ)) * transitionMatrix N r i j +
      if j = i then ENNReal.ofReal (ε : ℝ) else 0

/-- The lazy torus walk is the convex combination `(1 - ε) p + ε I`. -/
theorem lazyTransitionMatrix_apply
    (N : ℕ) (r ε : Set.Ioo (0 : ℝ) 1) (i j : Fin N) :
    lazyTransitionMatrix N r ε i j =
      ENNReal.ofReal (1 - (ε : ℝ)) * transitionMatrix N r i j +
        if j = i then ENNReal.ofReal (ε : ℝ) else 0 := rfl

/-- The canonical Markov-kernel view of the lazy torus walk. -/
@[expose] abbrev lazyTransitionKernel
    (N : ℕ) (r ε : Set.Ioo (0 : ℝ) 1) : Kernel (Fin N) (Fin N) :=
  discreteMatrixKernel (lazyTransitionMatrix N r ε)

/-- The lazy torus walk transition matrix viewed over `ℂ` for spectral calculations. -/
@[expose] def lazyTransitionMatrixComplex
    (N : ℕ) (r ε : Set.Ioo (0 : ℝ) 1) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦ (lazyTransitionMatrix N r ε i j).toReal

/-- The Fourier eigenvalue of the lazy torus walk at mode `k`. -/
@[expose] def lazyEigenvalue
    (N : ℕ) (r : Set.Ioo (0 : ℝ) 1) (ε : ℝ) (k : Fin N) : ℂ :=
  (1 - ε) * eigenvalue N r k + ε

/-- The threshold `ε₀` that selects the branch of the piecewise modulus formula for the lazy
walk on an even cycle. -/
@[expose] def lazyThreshold
    (N : ℕ) (r : Set.Ioo (0 : ℝ) 1) : ℝ :=
  ((1 - (2 * (r : ℝ) - 1) ^ 2) * Real.sin (2 * Real.pi / N) ^ 2) /
    (((1 - (2 * (r : ℝ) - 1) ^ 2) * Real.sin (2 * Real.pi / N) ^ 2) +
      2 * Real.cos (2 * Real.pi / N))

/-- The piecewise modulus formula for the lazy cycle walk. It gives `1 - 2 * ε` up to the
threshold and the modulus of the mode-one expression above it. -/
@[expose] def lazySecondModulusFormula
    (N : ℕ) (r : Set.Ioo (0 : ℝ) 1) (ε : ℝ) : ℝ :=
  if ε ≤ lazyThreshold N r then
    1 - 2 * ε
  else
    Real.sqrt
      (((1 - ε) * Real.cos (2 * Real.pi / N) + ε) ^ 2 +
        (((1 - ε) * (2 * (r : ℝ) - 1) * Real.sin (2 * Real.pi / N)) ^ 2))

/-- The proposition that the biased cycle walk is aperiodic if and only if its cycle size
`N` is odd. -/
@[expose] def aperiodicityParityCondition
    (N : ℕ) (r : Set.Ioo (0 : ℝ) 1) : Prop :=
  IsAperiodic (transitionKernel N r) ↔ Odd N

end ProbabilityTheory.CycleWalk

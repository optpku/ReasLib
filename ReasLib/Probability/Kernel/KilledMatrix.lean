/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Kernel.Matrix
public import Mathlib.Data.Matrix.Basic

/-!
# Matrices for killed kernels

`killedKernelMatrix` represents a discrete matrix kernel by its real singleton
masses, with rows on the killing set set to zero. `restrictedKernelMatrix` is indexed
by states outside that set and retains the original transition weights between those
states. The entry formulas identify both matrices directly in terms of the original
weights.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 19.
-/

public section

open MeasureTheory
open scoped ENNReal ProbabilityTheory Classical

noncomputable section

namespace ProbabilityTheory

universe u v

variable {E : Type u}
variable [MeasurableSpace E] [DiscreteMeasurableSpace E]

/-- The real singleton-mass matrix of `discreteMatrixKernel p` with zero rows on `A`. -/
@[expose]
def killedKernelMatrix (p : E → E → ℝ≥0∞) (A : Set E) : Matrix E E ℝ :=
  fun x y ↦ if x ∈ A then 0 else (((discreteMatrixKernel p) x) ({y} : Set E)).toReal

/-- The real matrix of the kernel `discreteMatrixKernel p` restricted to the
state space `E \ A`. -/
@[expose]
def restrictedKernelMatrix (p : E → E → ℝ≥0∞) (A : Set E) :
    Matrix (↥(Aᶜ)) (↥(Aᶜ)) ℝ :=
  fun x y ↦ (((discreteMatrixKernel p) x) ({(y : E)} : Set E)).toReal

-- Proof sketch: evaluate the kernel `discreteMatrixKernel p` on the singleton `{y}`; on a
-- discrete state space this singleton mass is exactly `p x y`, and the extra `if` kills the rows
-- indexed by `A`.
/-- Evaluating `killedKernelMatrix` gives zero on rows indexed by `A` and the real transition weight elsewhere. -/
theorem killedKernelMatrix_apply
    (p : E → E → ℝ≥0∞) (A : Set E) (x y : E) :
    killedKernelMatrix p A x y = if x ∈ A then 0 else (p x y).toReal := by
  -- Proof comment: the only extra structure in `killedKernelMatrix` is the row-killing `if`;
  -- outside `A`, singleton evaluation of `discreteMatrixKernel p` gives the matrix entry.
  by_cases hx : x ∈ A
  · simp [killedKernelMatrix, hx]
  · rw [killedKernelMatrix, ite_eq_right hx, ite_eq_right hx]
    simpa using
      congrArg ENNReal.toReal
        (discreteMatrixKernel_apply_singleton (p := p) (x := y) (y := x))

-- Proof sketch: on `Aᶜ` there is no row-killing term, and the singleton mass of
-- `discreteMatrixKernel p` is exactly the original transition weight `p x y`.
/-- On the restricted state space `E \ A`, `restrictedKernelMatrix` is the original transition
matrix written in real-valued coordinates. -/
theorem restrictedKernelMatrix_apply
    (p : E → E → ℝ≥0∞) (A : Set E) (x y : ↥(Aᶜ)) :
    restrictedKernelMatrix p A x y = (p x y).toReal := by
  -- Proof comment: on the restricted state space there is no killed-row branch, so singleton
  -- evaluation of the owner kernel directly returns the original transition weight.
  rw [restrictedKernelMatrix]
  simpa using
    congrArg ENNReal.toReal
      (discreteMatrixKernel_apply_singleton (p := p) (x := (y : E)) (y := (x : E)))

end ProbabilityTheory

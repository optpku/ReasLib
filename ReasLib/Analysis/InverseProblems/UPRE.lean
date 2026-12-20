/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InverseProblems.PredictiveRisk
public import ReasLib.Analysis.InverseProblems.InfluenceMatrix
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Order.Filter.Extr

/-!
# Unbiased predictive risk estimation

The UPRE value for an influence matrix adds a trace correction to the
normalized squared residual. The correction is the influence trace multiplied
by twice the noise variance divided by the data dimension, with the noise
variance then subtracted.

A parameterized family of influence matrices defines a UPRE objective, and
a UPRE-selected parameter minimizes this objective over the parameter type.
The module also defines the objective for a supplied residual family and
trace estimates.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 7.
-/

@[expose] public section

noncomputable section

universe u w

namespace UPRE

section TraceEstimate

variable {n : Type u} [Fintype n]
variable {τ : Type w}

/-- The trace-estimated UPRE objective uses the predictive risk of the residual
and the supplied estimate of the influence trace at each parameter. -/
def objectiveWithTraceEstimate (residual : τ → EuclideanSpace ℝ n)
    (traceEstimate : τ → ℝ) (σ : ℝ) : τ → ℝ :=
  fun a ↦ predictiveRisk (residual a) +
    (2 * σ ^ 2 / (Fintype.card n : ℝ)) * traceEstimate a - σ ^ 2

/-- At parameter `a`, the trace-estimated UPRE value is the predictive risk
plus the trace estimate scaled by `2 * σ ^ 2 / Fintype.card n`, minus `σ ^ 2`. -/
@[simp] theorem objectiveWithTraceEstimate_apply (residual : τ → EuclideanSpace ℝ n)
    (traceEstimate : τ → ℝ) (σ : ℝ) (a : τ) :
    objectiveWithTraceEstimate residual traceEstimate σ a =
      predictiveRisk (residual a) +
        (2 * σ ^ 2 / (Fintype.card n : ℝ)) * traceEstimate a - σ ^ 2 := rfl

end TraceEstimate

section UPREValue

variable {n : Type u} [Fintype n] [DecidableEq n]

/-- The fixed-influence-matrix UPRE value built from the regularized residual and trace term. -/
def value (A : Matrix n n ℝ) (σ : ℝ) (d : EuclideanSpace ℝ n) : ℝ :=
  predictiveRisk (regularizedResidual A d) +
    (2 * σ ^ 2 / (Fintype.card n : ℝ)) * Matrix.trace A - σ ^ 2

/-- The defining formula for `value`. -/
@[simp] theorem value_def (A : Matrix n n ℝ) (σ : ℝ) (d : EuclideanSpace ℝ n) :
    value A σ d =
      predictiveRisk (regularizedResidual A d) +
        (2 * σ ^ 2 / (Fintype.card n : ℝ)) * Matrix.trace A - σ ^ 2 := by
  simp [value]

end UPREValue

variable {n : Type u} [Fintype n] [DecidableEq n]
variable {τ : Type w}

/-- The UPRE objective associated to a family of influence matrices. -/
def objective (Afamily : τ → Matrix n n ℝ) (σ : ℝ) (d : EuclideanSpace ℝ n) : τ → ℝ :=
  fun a ↦ value (Afamily a) σ d

/-- The defining formula for `objective` in terms of `value`. -/
@[simp] theorem objective_apply (Afamily : τ → Matrix n n ℝ) (σ : ℝ)
    (d : EuclideanSpace ℝ n) (a : τ) :
    objective Afamily σ d a = value (Afamily a) σ d := by
  simp [objective]

/-- A parameter is a UPRE minimizer when it minimizes the objective on `Set.univ`. -/
def IsMinimizer (Afamily : τ → Matrix n n ℝ) (σ : ℝ) (d : EuclideanSpace ℝ n)
    (a : τ) : Prop :=
  IsMinOn (objective Afamily σ d) Set.univ a

/-- The defining characterization of `IsMinimizer`. -/
@[simp] theorem isMinimizer_iff (Afamily : τ → Matrix n n ℝ) (σ : ℝ)
    (d : EuclideanSpace ℝ n) (a : τ) :
    IsMinimizer Afamily σ d a ↔ IsMinOn (objective Afamily σ d) Set.univ a := Iff.rfl

end UPRE

end

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.MapComap
public import ReasLib.MeasureTheory.Function.TestFunction

/-!
# Laplace and characteristic functionals of kernels

These functionals integrate a test against each fiber of a kernel and average the
resulting exponential under a probability measure on the base. The Laplace functional
uses nonnegative measurable tests and converts a fiber integral of infinity to zero
before exponentiating. The characteristic functional uses the complex exponential of
the real integral of a bounded measurable test multiplied by the imaginary unit.

Pushing the kernel forward along a measurable map corresponds to precomposing the
Laplace test with that map.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 24.
-/

public section

open MeasureTheory
open scoped ENNReal

noncomputable section

universe u v w

namespace ProbabilityTheory.Kernel

variable {Ω : Type u} {E : Type v} [MeasurableSpace Ω] [MeasurableSpace E]

/-- The Laplace functional of a kernel `X` under a probability law `P` takes the Bochner
expectation of the exponential of the negated real conversion of the fiberwise lower integral
of `f`. The formula is defined for every extended nonnegative test function. An infinite fiber
integral is converted to zero by `ENNReal.toReal`, so its exponential is one. -/
@[expose]
def laplaceFunctionalToReal (X : Kernel Ω E) (P : ProbabilityMeasure Ω)
    (f : E → ℝ≥0∞) : ℝ :=
  ∫ ω, Real.exp (-(∫⁻ x, f x ∂X ω).toReal) ∂(P : Measure Ω)

/-- A measurable pushforward of a kernel along `φ` acts on its Laplace functional by
precomposing the measurable test `f` with `φ`. -/
theorem laplaceFunctionalToReal_map {F : Type w} [MeasurableSpace F]
    (X : Kernel Ω E) (P : ProbabilityMeasure Ω) {φ : E → F} (hφ : Measurable φ)
    (f : F → ℝ≥0∞) (hf : Measurable f) :
    laplaceFunctionalToReal (X.map φ) P f = laplaceFunctionalToReal X P (f ∘ φ) := by
  unfold laplaceFunctionalToReal
  refine integral_congr_ae ?_
  exact Filter.Eventually.of_forall fun ω ↦
    congrArg (fun t : ℝ≥0∞ ↦ Real.exp (-t.toReal)) (Kernel.lintegral_map X hφ ω hf)

/-- The Laplace functional of a kernel `X` under a probability law `P` is the expectation of
the exponential of the negative real conversion of the fiberwise lower Lebesgue integral of a
nonnegative measurable test `f`. If the fiber integral is infinite, `ENNReal.toReal` sends it to
zero and the exponential is one. -/
@[expose]
def laplaceFunctional (X : Kernel Ω E) (P : ProbabilityMeasure Ω)
    (f : NonnegativeMeasurableFunction E) : ℝ :=
  laplaceFunctionalToReal X P f.toFun

/-- The Laplace functional is the expectation of the exponential of the negated real
conversion of the fiberwise lower Lebesgue integral. -/
theorem laplaceFunctional_def (X : Kernel Ω E) (P : ProbabilityMeasure Ω)
    (f : NonnegativeMeasurableFunction E) :
    laplaceFunctional X P f =
      ∫ ω, Real.exp (-((∫⁻ x, f x ∂ X ω).toReal)) ∂(P : Measure Ω) := by
  rfl

/-- The characteristic functional of a kernel `X` under a probability law `P` is the
expectation of `exp (i ∫ f dX)` for a bounded measurable real-valued test `f`. The inner real
and outer complex Bochner integrals use the total integral, which is zero for a nonintegrable
integrand. -/
@[expose]
def characteristicFunctional (X : Kernel Ω E) (P : ProbabilityMeasure Ω)
    (f : RealValuedBoundedMeasurableFunction E) : ℂ :=
  ∫ ω, Complex.exp (((∫ x, f x ∂ X ω : ℝ) : ℂ) * Complex.I) ∂(P : Measure Ω)

/-- The characteristic functional is the complex Bochner expectation of the exponential
of the fiberwise real integral cast to `ℂ` and multiplied by `I`. -/
theorem characteristicFunctional_def (X : Kernel Ω E) (P : ProbabilityMeasure Ω)
    (f : RealValuedBoundedMeasurableFunction E) :
    characteristicFunctional X P f =
      ∫ ω, Complex.exp (((∫ x, f x ∂ X ω : ℝ) : ℂ) * Complex.I) ∂(P : Measure Ω) := by
  rfl

end ProbabilityTheory.Kernel

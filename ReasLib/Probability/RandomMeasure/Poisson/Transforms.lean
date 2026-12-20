/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import ReasLib.MeasureTheory.Function.TestFunction
public import ReasLib.Probability.RandomMeasure.Poisson
public import ReasLib.Probability.RandomMeasure.Transforms
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Laplace and characteristic transforms of Poisson point processes

This module formulates the Poisson Laplace identity for nonnegative measurable
tests and the characteristic-function identity for bounded real measurable
tests under the required integrability hypotheses. The Laplace definitions
use `ENNReal.toReal`, which sends infinity to zero.

A measurable pushforward of the intensity acts on the Laplace functional
by precomposition of the test. The module also proves that the corresponding
kernel identity is preserved by a measurable image whose intensity is
locally finite.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 24.
-/

public section

open MeasureTheory
open scoped ENNReal

noncomputable section

universe u v w

namespace ProbabilityTheory.PoissonPointProcess

variable {Ω : Type u} [MeasurableSpace Ω]
variable {E : Type v} [MeasurableSpace E]

/-- The Poisson Laplace functional with intensity `μ` is the exponential of the negated real
conversion of the lower integral of `1 - exp (-f.toReal)`, with the exponential embedded in
`ℝ≥0∞` before subtraction. The formula accepts every extended nonnegative test function.
A test value of infinity contributes zero to the integrand, and an infinite lower integral
gives functional value one, by the convention `ENNReal.toReal ⊤ = 0`. -/
@[expose]
def laplaceFunctionalToReal (μ : Measure E) (f : E → ℝ≥0∞) : ℝ :=
  Real.exp (-(∫⁻ x, (1 : ℝ≥0∞) - ENNReal.ofReal (Real.exp (-(f x).toReal)) ∂μ).toReal)

/-- The Poisson Laplace functional for a pushed-forward intensity along a measurable map `φ`
is obtained by precomposing the measurable test `f` with `φ`. -/
theorem laplaceFunctionalToReal_map {F : Type w} [MeasurableSpace F]
    (μ : Measure E) {φ : E → F} (hφ : Measurable φ)
    (f : F → ℝ≥0∞) (hf : Measurable f) :
    laplaceFunctionalToReal (μ.map φ) f = laplaceFunctionalToReal μ (f ∘ φ) := by
  have h_integrand :
      Measurable fun y : F ↦ 1 - ENNReal.ofReal (Real.exp (-(f y).toReal)) :=
    (measurable_const_sub (1 : ℝ≥0∞)).comp (hf.ennreal_toReal.neg.exp.ennreal_ofReal)
  exact congrArg (fun t : ℝ≥0∞ ↦ Real.exp (-t.toReal))
    (MeasureTheory.lintegral_map h_integrand hφ)

/-- The Laplace-transform identity for a measure-valued map `X` under `P` with intensity
parameter `μ`. For every nonnegative measurable test `f`, the expected exponential of the
negated fiber integral equals the exponential of the negated intensity integral of
`1 - exp (-f)`. The extended nonnegative integrals are converted using `ENNReal.toReal`,
which sends infinity to zero. -/
@[expose]
def laplaceFormula
    (P : ProbabilityMeasure Ω) (μ : Measure E) (X : Ω → Measure E) : Prop :=
  ∀ f : NonnegativeMeasurableFunction E,
    ∫ ω, Real.exp (-((∫⁻ x, f x ∂X ω).toReal)) ∂(P : Measure Ω) =
      laplaceFunctionalToReal μ f.toFun

/-- The characteristic-function identity for a measure-valued map `X` under `P` with
intensity parameter `μ`. For every bounded measurable real test `f` that is integrable
against `X ω` for almost every `ω` under `P` and for which `exp (i f) - 1` is integrable
against `μ`, the expectation of `exp (i ∫ f dX)` equals `exp (∫ (exp (i f) - 1) dμ)`. -/
@[expose]
def characteristicFormula
    (P : ProbabilityMeasure Ω) (μ : Measure E) (X : Ω → Measure E) : Prop :=
  ∀ f : RealValuedBoundedMeasurableFunction E,
    (∀ᵐ ω ∂(P : Measure Ω), Integrable f (X ω)) →
    Integrable (fun x ↦ Complex.exp ((f x : ℂ) * Complex.I) - 1) μ →
      ∫ ω, Complex.exp ((((∫ x, f x ∂X ω : ℝ) : ℂ) * Complex.I)) ∂(P : Measure Ω) =
        Complex.exp (∫ x, (Complex.exp ((f x : ℂ) * Complex.I) - 1) ∂μ)

variable [TopologicalSpace E] [Bornology E]

/-- The proposition that the Poisson point-process hypothesis for `X` of intensity `μ`
under `P` implies the Laplace-transform identity for every nonnegative measurable test. -/
@[expose]
def laplaceStatement
    (P : ProbabilityMeasure Ω) (μ : Measure E) (X : Ω → Measure E) : Prop :=
  IsPoissonPointProcess μ P X →
    laplaceFormula P μ X

/-- The proposition that the Poisson point-process hypothesis for `X` of intensity `μ`
under `P` implies the characteristic-function identity for bounded measurable real tests
with almost-everywhere fiber integrability and an intensity-integrable `exp (i f) - 1`. -/
@[expose]
def characteristicStatement
    (P : ProbabilityMeasure Ω) (μ : Measure E) (X : Ω → Measure E) : Prop :=
  IsPoissonPointProcess μ P X →
    characteristicFormula P μ X

/-- The conjunction of the Laplace and characteristic transform statements for `X` as a
Poisson point process of intensity `μ` under `P`. -/
@[expose]
def transformStatement
    (P : ProbabilityMeasure Ω) (μ : Measure E) (X : Ω → Measure E) : Prop :=
  laplaceStatement P μ X ∧
    characteristicStatement P μ X

/-- The Laplace statement unfolds to the implication from the Poisson point-process
hypothesis to the Laplace-transform identity. -/
theorem laplaceStatement_iff
    (P : ProbabilityMeasure Ω) (μ : Measure E) (X : Ω → Measure E) :
    laplaceStatement P μ X ↔
      (IsPoissonPointProcess μ P X → laplaceFormula P μ X) := by
  rfl

/-- The characteristic statement unfolds to the implication from the Poisson point-process
hypothesis to the characteristic-function identity on its integrability domain. -/
theorem characteristicStatement_iff
    (P : ProbabilityMeasure Ω) (μ : Measure E) (X : Ω → Measure E) :
    characteristicStatement P μ X ↔
      (IsPoissonPointProcess μ P X → characteristicFormula P μ X) := by
  rfl

/-- The joint transform statement unfolds to the conjunction of the Laplace statement
and the characteristic statement on its integrability domain. -/
theorem transformStatement_iff
    (P : ProbabilityMeasure Ω) (μ : Measure E) (X : Ω → Measure E) :
    transformStatement P μ X ↔
      laplaceStatement P μ X ∧ characteristicStatement P μ X := by
  rfl

end ProbabilityTheory.PoissonPointProcess

namespace ProbabilityTheory

variable {Ω : Type u} [MeasurableSpace Ω]
variable {E : Type v} [MeasurableSpace E] [TopologicalSpace E]

/-- The kernel `X` under the probability law `P` has a locally finite Poisson Laplace
functional with intensity `μ` if `μ` is locally finite and the kernel and Poisson Laplace
functionals agree for every measurable extended nonnegative test. Both functionals use the
real conversion `ENNReal.toReal`. -/
@[expose]
def HasLocallyFinitePoissonLaplaceFunctional
    (P : ProbabilityMeasure Ω) (X : Kernel Ω E) (μ : Measure E) : Prop :=
  IsLocallyFiniteMeasure μ ∧
    ∀ f : E → ℝ≥0∞, Measurable f →
      X.laplaceFunctionalToReal P f = PoissonPointProcess.laplaceFunctionalToReal μ f

/-- The locally finite Poisson Laplace property is equivalent to local finiteness of the
intensity and the Laplace-functional identity on every measurable extended nonnegative test. -/
theorem hasLocallyFinitePoissonLaplaceFunctional_iff
    (P : ProbabilityMeasure Ω) (X : Kernel Ω E) (μ : Measure E) :
    HasLocallyFinitePoissonLaplaceFunctional P X μ ↔
      IsLocallyFiniteMeasure μ ∧
        ∀ f : E → ℝ≥0∞, Measurable f →
          X.laplaceFunctionalToReal P f = PoissonPointProcess.laplaceFunctionalToReal μ f :=
  Iff.rfl

/-- A measurable image of a kernel with the locally finite Poisson Laplace property has the
same property with the pushed-forward intensity, provided that intensity is locally finite. -/
theorem HasLocallyFinitePoissonLaplaceFunctional.map
    {F : Type w} [MeasurableSpace F] [TopologicalSpace F]
    (P : ProbabilityMeasure Ω) (X : Kernel Ω E) (μ : Measure E)
    (hX : HasLocallyFinitePoissonLaplaceFunctional P X μ)
    {φ : E → F} (hφ : Measurable φ) (hμφ : IsLocallyFiniteMeasure (μ.map φ)) :
    HasLocallyFinitePoissonLaplaceFunctional P (X.map φ) (μ.map φ) := by
  rw [hasLocallyFinitePoissonLaplaceFunctional_iff] at hX ⊢
  refine ⟨hμφ, ?_⟩
  intro f hf
  calc
    (X.map φ).laplaceFunctionalToReal P f = X.laplaceFunctionalToReal P (f ∘ φ) :=
      X.laplaceFunctionalToReal_map P hφ f hf
    _ = PoissonPointProcess.laplaceFunctionalToReal μ (f ∘ φ) :=
      hX.2 (f ∘ φ) (hf.comp hφ)
    _ = PoissonPointProcess.laplaceFunctionalToReal (μ.map φ) f :=
      (PoissonPointProcess.laplaceFunctionalToReal_map μ hφ f hf).symm

end ProbabilityTheory

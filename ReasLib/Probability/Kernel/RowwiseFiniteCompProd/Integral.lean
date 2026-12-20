/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Kernel.RowwiseFiniteCompProd
public import ReasLib.MeasureTheory.Integral.EReal
import ReasLib.MeasureTheory.BorelSpace.EReal
import Mathlib.MeasureTheory.Group.Arithmetic

/-!
# Iterated integrals for rowwise finite kernels

For a finite base measure and a rowwise finite kernel, the lower integral
of the nonnegative part of a measurable extended-real function against
their joint measure is the iterated lower integral, with the kernel row
integrated first. For an integrable extended-real function, its signed
integral is the difference of the corresponding iterated lower integrals
of the positive and negative parts.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 14.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

universe u v

variable {Ω₁ : Type u} {Ω₂ : Type v} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
variable (μ : Measure Ω₁) [IsFiniteMeasure μ] (κ : Kernel Ω₁ Ω₂)

/-- For a finite base measure and a rowwise finite kernel, the lower integral of the
nonnegative part of a measurable extended-real-valued function against the joint measure
equals its iterated lower integral, with the kernel row integrated first. -/
theorem MeasureTheory.Measure.lintegral_toENNReal_rowwiseFiniteCompProd
    (hκ : IsFiniteTransitionKernel κ) {f : Ω₁ × Ω₂ → EReal} (hf : Measurable f) :
    ∫⁻ z, (f z).toENNReal ∂Measure.rowwiseFiniteCompProd μ κ hκ =
      ∫⁻ ω₁, ∫⁻ ω₂, (f (ω₁, ω₂)).toENNReal ∂κ ω₁ ∂μ :=
  Measure.lintegral_rowwiseFiniteCompProd μ κ hκ hf.ereal_toENNReal

/-- For an extended-real-valued function integrable against the joint measure of a finite
base measure and a rowwise finite kernel, the signed integral is the difference in `EReal`
of the iterated lower integrals of its positive and negative parts, with each kernel row
integrated first. -/
theorem MeasureTheory.EReal.integralOfDefined_rowwiseFiniteCompProd
    (hκ : IsFiniteTransitionKernel κ) {f : Ω₁ × Ω₂ → EReal}
    (hf : MeasureTheory.EReal.Integrable f (Measure.rowwiseFiniteCompProd μ κ hκ)) :
    MeasureTheory.EReal.integralOfDefined f (Measure.rowwiseFiniteCompProd μ κ hκ) hf.defined =
      ((∫⁻ ω₁, ∫⁻ ω₂, (f (ω₁, ω₂)).toENNReal ∂κ ω₁ ∂μ) : EReal) -
        ((∫⁻ ω₁, ∫⁻ ω₂, (-f (ω₁, ω₂)).toENNReal ∂κ ω₁ ∂μ) : EReal) := by
  rw [MeasureTheory.EReal.integralOfDefined_def]
  have hpos := Measure.lintegral_toENNReal_rowwiseFiniteCompProd μ κ hκ (f := f) hf.1
  have hneg := Measure.lintegral_toENNReal_rowwiseFiniteCompProd μ κ hκ
    (f := fun z ↦ -f z) hf.1.neg
  rw [hpos, hneg]

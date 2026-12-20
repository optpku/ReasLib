/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.Kernel.Defs

/-!
# Rowwise finite and σ-finite kernels

A transition kernel is rowwise finite or rowwise σ-finite when every row
measure has the corresponding property. A uniform finite bound on row
masses implies rowwise finiteness, which in turn implies rowwise σ-finiteness.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 8.
-/

public section

open MeasureTheory

namespace ProbabilityTheory

universe u v

variable {Ω₁ : Type u} {Ω₂ : Type v}
variable [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]

/-- A finite transition kernel has finite measures as fibers. The class
`IsFiniteKernel` requires in addition a uniform finite bound on the fiber masses. -/
@[expose] def IsFiniteTransitionKernel (κ : Kernel Ω₁ Ω₂) : Prop :=
  ∀ ω₁, IsFiniteMeasure (κ ω₁)

/-- Each fiber of a rowwise finite kernel is a finite measure. -/
theorem IsFiniteTransitionKernel.isFiniteMeasure {κ : Kernel Ω₁ Ω₂}
    (hκ : IsFiniteTransitionKernel κ) (ω₁ : Ω₁) : IsFiniteMeasure (κ ω₁) :=
  hκ ω₁

/-- A kernel with a uniform finite bound on its fiber masses is rowwise finite. -/
theorem isFiniteTransitionKernel_of_isFiniteKernel (κ : Kernel Ω₁ Ω₂) [IsFiniteKernel κ] :
    IsFiniteTransitionKernel κ :=
  fun _ ↦ inferInstance

/-- A σ-finite transition kernel has σ-finite measures as fibers. The s-finite kernel
class `IsSFiniteKernel` instead describes a countable sum of uniformly finite kernels. -/
@[expose] def IsSigmaFiniteTransitionKernel (κ : Kernel Ω₁ Ω₂) : Prop :=
  ∀ ω₁, SigmaFinite (κ ω₁)

/-- Each fiber of a rowwise σ-finite kernel is a σ-finite measure. -/
theorem IsSigmaFiniteTransitionKernel.sigmaFinite {κ : Kernel Ω₁ Ω₂}
    (hκ : IsSigmaFiniteTransitionKernel κ) (ω₁ : Ω₁) : SigmaFinite (κ ω₁) :=
  hκ ω₁

/-- A rowwise finite kernel is rowwise σ-finite. -/
theorem isSigmaFiniteTransitionKernel_of_isFiniteTransitionKernel {κ : Kernel Ω₁ Ω₂}
    (hκ : IsFiniteTransitionKernel κ) : IsSigmaFiniteTransitionKernel κ :=
  fun ω₁ ↦ @IsFiniteMeasure.toSigmaFinite _ _ (κ ω₁) (hκ.isFiniteMeasure ω₁)

end ProbabilityTheory

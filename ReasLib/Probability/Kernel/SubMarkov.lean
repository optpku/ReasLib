/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Kernel.RowwiseFinite
public import Mathlib.Probability.Kernel.Composition.Prod

/-!
# Sub-Markov kernels

A sub-Markov kernel has total mass at most one in each row. This bound implies
both uniform finiteness and rowwise finiteness. It is preserved by composition,
measurable changes of input, measurable pushforwards of output, and pairing an
input with its output. Markov kernels satisfy the bound with equality.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 8.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

universe u v w

variable {Ω₁ : Type u} {Ω₂ : Type v} {Ω₃ : Type w}
variable [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace Ω₃]

/-- A sub-Markov or substochastic kernel has total mass at most one in every fiber. -/
@[expose] def IsSubMarkovKernel (κ : Kernel Ω₁ Ω₂) : Prop :=
  ∀ ω₁, κ ω₁ univ ≤ 1

/-- The fiber of a sub-Markov kernel at any input has total mass at most one. -/
theorem IsSubMarkovKernel.measure_univ_le_one {κ : Kernel Ω₁ Ω₂}
    (hκ : IsSubMarkovKernel κ) (ω₁ : Ω₁) : κ ω₁ univ ≤ 1 :=
  hκ ω₁

/-- A sub-Markov kernel is finite with a uniform mass bound of one. -/
theorem IsSubMarkovKernel.isFiniteKernel {κ : Kernel Ω₁ Ω₂}
    (hκ : IsSubMarkovKernel κ) : IsFiniteKernel κ :=
  ⟨⟨1, ENNReal.one_lt_top, hκ⟩⟩

/-- A sub-Markov kernel is rowwise finite. -/
theorem IsSubMarkovKernel.isFiniteTransitionKernel {κ : Kernel Ω₁ Ω₂}
    (hκ : IsSubMarkovKernel κ) : IsFiniteTransitionKernel κ :=
  fun ω₁ ↦ ⟨lt_of_le_of_lt (hκ.measure_univ_le_one ω₁) ENNReal.one_lt_top⟩

/-- Applying a sub-Markov kernel `η` after a sub-Markov kernel `κ` gives a sub-Markov kernel. -/
theorem IsSubMarkovKernel.comp {κ : Kernel Ω₁ Ω₂} {η : Kernel Ω₂ Ω₃}
    (hη : IsSubMarkovKernel η) (hκ : IsSubMarkovKernel κ) :
    IsSubMarkovKernel (η ∘ₖ κ) := by
  intro ω₁
  rw [Kernel.comp_apply' _ _ _ MeasurableSet.univ]
  calc
    (∫⁻ ω₂, η ω₂ univ ∂κ ω₁) ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂κ ω₁ :=
      lintegral_mono fun ω₂ ↦ hη.measure_univ_le_one ω₂
    _ = κ ω₁ univ := lintegral_one
    _ ≤ 1 := hκ.measure_univ_le_one ω₁

/-- The pushforward of a sub-Markov kernel along a measurable output map is sub-Markov. -/
theorem IsSubMarkovKernel.map {κ : Kernel Ω₁ Ω₂}
    (hκ : IsSubMarkovKernel κ) {f : Ω₂ → Ω₃} (hf : Measurable f) :
    IsSubMarkovKernel (κ.map f) := by
  intro ω₁
  rw [Kernel.map_apply' _ hf _ MeasurableSet.univ]
  simpa using hκ.measure_univ_le_one ω₁

/-- Precomposing a sub-Markov kernel with a measurable input map gives a sub-Markov kernel. -/
theorem IsSubMarkovKernel.comap {κ : Kernel Ω₁ Ω₂}
    (hκ : IsSubMarkovKernel κ) {g : Ω₃ → Ω₁} (hg : Measurable g) :
    IsSubMarkovKernel (κ.comap g hg) := by
  intro ω₃
  simpa [Kernel.comap_apply'] using hκ.measure_univ_le_one (g ω₃)

/-- Pairing the input with the output of a sub-Markov kernel gives a sub-Markov kernel. -/
theorem IsSubMarkovKernel.id_prod {κ : Kernel Ω₁ Ω₂}
    (hκ : IsSubMarkovKernel κ) : IsSubMarkovKernel (Kernel.id ×ₖ κ) := by
  have hs : IsSFiniteKernel κ := Kernel.IsFiniteKernel.isSFiniteKernel (h := hκ.isFiniteKernel)
  intro ω₁
  rw [@Kernel.id_prod_apply' _ _ _ _ κ hs ω₁ _ MeasurableSet.univ, preimage_univ]
  exact hκ.measure_univ_le_one ω₁

/-- A Markov kernel is sub-Markov because each fiber is a probability measure. -/
theorem isSubMarkovKernel_of_isMarkovKernel (κ : Kernel Ω₁ Ω₂) [IsMarkovKernel κ] :
    IsSubMarkovKernel κ := by
  intro ω₁
  let hω : IsProbabilityMeasure (κ ω₁) := inferInstance
  exact le_of_eq hω.measure_univ

end ProbabilityTheory

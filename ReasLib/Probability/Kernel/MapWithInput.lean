/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.Composition.Prod

/-!
# Input-dependent pushforwards of kernels

`Kernel.mapWithInput` pairs each input with the output of its kernel row, then
pushes the pair forward by a function that can depend on both coordinates. This
construction preserves s-finiteness. For a jointly measurable transform each row is
the pushforward by the corresponding section, and integrals against that row are
computed by composing the integrand with the section.
-/

public section

noncomputable section

open scoped MeasureTheory

namespace ProbabilityTheory.Kernel

universe u v w

variable {α : Type u} {β : Type v} {γ : Type w}
variable [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

/-- The kernel obtained by pairing the input `x` with a `κ x`-sample and then applying the
`x`-dependent transform `fun (x, y) ↦ g x y`. -/
@[expose] def mapWithInput (κ : Kernel α β) (g : α → β → γ) : Kernel α γ :=
  (Kernel.id ×ₖ κ).map (Function.uncurry g)

/-- The input-dependent pushforward of an s-finite kernel is s-finite. -/
instance IsSFiniteKernel.mapWithInput (κ : Kernel α β) [IsSFiniteKernel κ] (g : α → β → γ) :
    IsSFiniteKernel (mapWithInput κ g) := by
  rw [Kernel.mapWithInput]
  infer_instance

/-- For an s-finite kernel `κ` and jointly measurable `g`, `Kernel.mapWithInput κ g x`
is the pushforward of `κ x` by `g x`. -/
theorem mapWithInput_apply
    (κ : Kernel α β) [IsSFiniteKernel κ] {g : α → β → γ}
    (hg : Measurable (Function.uncurry g)) (x : α) :
    mapWithInput κ g x = (κ x).map (g x) := by
  -- Unfold the kernel transform and evaluate it on measurable sets.
  ext s hs
  rw [mapWithInput, Kernel.map_apply' _ hg x hs]
  rw [Kernel.id_prod_apply' (κ := κ) x (s := Function.uncurry g ⁻¹' s) (hs := hg hs)]
  exact (MeasureTheory.Measure.map_apply hg.of_uncurry_left hs).symm

/-- Integrating a measurable real-valued function against the input-dependent pushforward
of an s-finite kernel at `x` is the same as integrating its composition with `g x`
against the original kernel row. -/
theorem integral_mapWithInput
    (κ : Kernel α β) [IsSFiniteKernel κ] {g : α → β → γ}
    (hg : Measurable (Function.uncurry g)) (x : α) {f : γ → ℝ} (hf : Measurable f) :
    ∫ y, f y ∂ mapWithInput κ g x = ∫ z, f (g x z) ∂ κ x := by
  rw [mapWithInput_apply κ hg x]
  exact MeasureTheory.integral_map hg.of_uncurry_left.aemeasurable
    hf.stronglyMeasurable.aestronglyMeasurable

end ProbabilityTheory.Kernel

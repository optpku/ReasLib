/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Source: https://github.com/ShangtongZhang/rl-theory-in-lean
See LICENSES/LeanRLTheory.LICENSE for the MIT terms.
Project credit: https://github.com/optpku/ReasBook
-/

module

public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
# Measurable sections of products

Fixing either coordinate in a product gives a measurable map from the other
factor into the product. Pulling a measurable set back along this map gives a
measurable section, and composing a measurable function with it gives a
measurable function of the remaining coordinate.
Currying a jointly measurable function gives a measurable map into a function
space equipped with the coordinatewise product σ-algebra.
-/

public section

/-
The following notice applies to Measurable.of_uncurry.
SPDX-License-Identifier: MIT
SPDX-FileCopyrightText: 2025 Shangtong Zhang <shangtong.zhang.cs@gmail.com>
Authors: Shangtong Zhang
-/

/-- If the uncurried function is measurable on the product, the curried
function is measurable into the function space with its coordinatewise
product σ-algebra. -/
lemma Measurable.of_uncurry
  {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  {f : α → β → γ} (h : Measurable (Function.uncurry f))
  : Measurable f := by
    apply measurable_pi_iff.mpr
    intro a
    apply Measurable.of_uncurry_right h

variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]

/-- Fixing the first coordinate of a measurable set in a product gives a measurable section
in the second factor. -/
theorem MeasurableSet.preimage_prodMk_left
    {A : Set (Ω₁ × Ω₂)} (hA : MeasurableSet A) (ω₁ : Ω₁) :
    MeasurableSet {ω₂ : Ω₂ | (ω₁, ω₂) ∈ A} := by
  simpa only [Set.preimage] using hA.preimage (measurable_prodMk_left (x := ω₁))

/-- Fixing the second coordinate of a measurable set in a product gives a measurable section
in the first factor. -/
theorem MeasurableSet.preimage_prodMk_right
    {A : Set (Ω₁ × Ω₂)} (hA : MeasurableSet A) (ω₂ : Ω₂) :
    MeasurableSet {ω₁ : Ω₁ | (ω₁, ω₂) ∈ A} := by
  simpa only [Set.preimage] using hA.preimage (measurable_prodMk_right (y := ω₂))

variable {γ : Type*} [MeasurableSpace γ]

/-- Fixing the first coordinate of a measurable function on a product gives a measurable
function on the second factor. -/
theorem Measurable.comp_prodMk_left
    {f : Ω₁ × Ω₂ → γ} (hf : Measurable f) (ω₁ : Ω₁) :
    Measurable (fun ω₂ : Ω₂ ↦ f (ω₁, ω₂)) :=
  hf.comp measurable_prodMk_left

/-- Fixing the second coordinate of a measurable function on a product gives a measurable
function on the first factor. -/
theorem Measurable.comp_prodMk_right
    {f : Ω₁ × Ω₂ → γ} (hf : Measurable f) (ω₂ : Ω₂) :
    Measurable (fun ω₁ : Ω₁ ↦ f (ω₁, ω₂)) :=
  hf.comp measurable_prodMk_right

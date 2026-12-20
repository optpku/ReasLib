/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Exchangeability
public import Mathlib.Data.Fin.Embedding

/-!
# Infinite exchangeable extensions

A finite family admits an infinite exchangeable extension if it is the
initial segment of an exchangeable sequence on the same measured space.
Such a family is exchangeable. The extension property is preserved by
pulling back all coordinates along a map whose law is the original measure.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 12.
-/

public section

open MeasureTheory

namespace ProbabilityTheory

universe u v

variable {Ω : Type u} {S : Type v} [MeasurableSpace Ω] [MeasurableSpace S]

/-- A finite family `X : Fin n → Ω → S` admits an infinite exchangeable extension if it is the
initial segment of an infinite exchangeable sequence on the same measured space. -/
@[expose]
def HasInfiniteExchangeableExtension {n : ℕ} (X : Fin n → Ω → S) (μ : Measure Ω) : Prop :=
  ∃ Y : ℕ → Ω → S, IsExchangeable Y μ ∧ X = Y ∘ Fin.valEmbedding

/-- Any finite family admitting an infinite exchangeable extension is exchangeable. -/
theorem HasInfiniteExchangeableExtension.isExchangeable {n : ℕ}
    {X : Fin n → Ω → S} {μ : Measure Ω} (hX : HasInfiniteExchangeableExtension X μ) :
    IsExchangeable X μ := by
  rcases hX with ⟨Y, hY, rfl⟩
  exact hY.comp_embedding Fin.valEmbedding

/-- Pulling an infinite exchangeable extension back along a map with
the prescribed law preserves the extension property. -/
theorem HasInfiniteExchangeableExtension.comp_hasLaw
    {n : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {S : Type*} [MeasurableSpace S]
    {μ : Measure Ω} {ν : Measure Ω'} {X : Fin n → Ω → S} {T : Ω' → Ω}
    (hX : HasInfiniteExchangeableExtension X μ) (hT : HasLaw T μ ν) :
    HasInfiniteExchangeableExtension (fun i ω ↦ X i (T ω)) ν := by
  rcases hX with ⟨Y, hY, rfl⟩
  -- Proof comment: pull back the full infinite extension coordinatewise along the same map.
  refine ⟨fun k ω ↦ Y k (T ω), hY.comp_hasLaw hT, ?_⟩
  funext i ω
  rfl

end ProbabilityTheory

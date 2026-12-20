/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Basic

/-!
# Cofinal reindexing of nets

A monotone reindexing preserves the limit of a convergent net when its values
eventually lie above each original index. The subnet criterion
`Net.isSubnetOfVia_iff` expresses this eventual bound as convergence of
the index map from `atTop` to `atTop`.

## References

* Heinz H. Bauschke and Patrick L. Combettes,
  *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, Chapter 1.
-/

public section

open Filter

universe u v w

/-- A monotone map whose tails are cofinal reindexes a net converging at `atTop`
    to a net with the same limit. -/
theorem tendsto_comp_atTop_of_monotone_cofinal
    {A : Type u} {B : Type v} {X : Type w}
    [Preorder A] [Preorder B] [TopologicalSpace X]
    {x : A → X} {k : B → A} {x₀ : X}
    (hx : Tendsto x atTop (nhds x₀)) (hk_mono : Monotone k)
    (hk_cofinal : ∀ a₀ : A, ∃ b₀ : B, ∀ b : B, b₀ ≤ b → a₀ ≤ k b) :
    Tendsto (x ∘ k) atTop (nhds x₀) := by
  simpa [Function.comp] using hx.comp <|
    hk_mono.tendsto_atTop_atTop fun a₀ ↦ by
      rcases hk_cofinal a₀ with ⟨b₀, hb₀⟩
      exact ⟨b₀, hb₀ b₀ le_rfl⟩

namespace Net

variable {X : Type u} {A : Type v} {B : Type w}

/-- For directed preorders with a nonempty codomain index, a reindexed net
    `y = x ∘ k` has a cofinal index map exactly when `k` tends to `atTop`. -/
theorem isSubnetOfVia_iff [Preorder A] [Preorder B] [IsDirectedOrder A] [IsDirectedOrder B]
    [Nonempty B] {x : A → X} {y : B → X} {k : B → A} :
    (y = x ∘ k ∧ ∀ a : A, ∃ d : B, ∀ b : B, d ≤ b → a ≤ k b) ↔
      y = x ∘ k ∧ Tendsto k atTop atTop := by
  rw [tendsto_atTop_atTop]

end Net

end

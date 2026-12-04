/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Upstream attribution: https://github.com/imathwy/DFP_wolfe_local/blob/e308927f5b7930bdd002f0c0e42b9d112ad821cb/README.md (formalization author).
Upstream source: https://github.com/imathwy/DFP_wolfe_local/blob/e308927f5b7930bdd002f0c0e42b9d112ad821cb/ReasLib/Topology/Filter/UncurrySlice.lean
-/

module

public import Mathlib.Order.Filter.Tendsto
public import Mathlib.Topology.Constructions.SumProd

public section

open Filter
open scoped Topology

namespace Filter.EventuallyEq

/-!
Fixed-coordinate slices of a jointly eventual equality.  The two directions are
kept as separate declarations so callers can use the coordinate that is held
constant without rebuilding the product-filter map.
-/

/-- An eventual equality of uncurried maps near a pair restricts to
the second-coordinate slice through a fixed first coordinate. -/
theorem uncurry_slice
    {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {f g : α → β → γ} {a : α} {b : β}
    (h : Function.uncurry f =ᶠ[𝓝 (a, b)] Function.uncurry g) :
    f a =ᶠ[𝓝 b] g a := by
  have hslice : Tendsto (fun y : β ↦ (a, y)) (𝓝 b) (𝓝 (a, b)) := by
    exact (continuous_const.prodMk continuous_id).tendsto b
  have hcomp := h.comp_tendsto hslice
  have hleft : Function.uncurry f ∘ (fun y : β ↦ (a, y)) = f a := by
    funext y
    rfl
  have hright : Function.uncurry g ∘ (fun y : β ↦ (a, y)) = g a := by
    funext y
    rfl
  simpa only [hleft, hright] using hcomp

/-- An eventual equality of uncurried maps near a pair restricts to
the first-coordinate slice through a fixed second coordinate. -/
theorem uncurry_slice_left
    {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {f g : α → β → γ} {a : α} {b : β}
    (h : Function.uncurry f =ᶠ[𝓝 (a, b)] Function.uncurry g) :
    (fun x : α ↦ f x b) =ᶠ[𝓝 a] (fun x : α ↦ g x b) := by
  have hslice : Tendsto (fun x : α ↦ (x, b)) (𝓝 a) (𝓝 (a, b)) := by
    exact (continuous_id.prodMk continuous_const).tendsto a
  have hcomp := h.comp_tendsto hslice
  have hleft : Function.uncurry f ∘ (fun x : α ↦ (x, b)) = (fun x : α ↦ f x b) := by
    funext x
    rfl
  have hright : Function.uncurry g ∘ (fun x : α ↦ (x, b)) = (fun x : α ↦ g x b) := by
    funext x
    rfl
  simpa only [hleft, hright] using hcomp

/-- If two curried families agree on the fixed second-coordinate slice at `b` and
wherever `P` holds, their uncurried maps agree eventually near each `(a, b)` with
`a ∈ K` provided that the slice and `P` eventually cover each such neighborhood. -/
theorem uncurry_of_eq_or
    {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {K : Set α} {b : β} {f g : α → β → γ} {P : α → β → Prop}
    (hbase : ∀ a, f a b = g a b)
    (hcertificate : ∀ a y, P a y → f a y = g a y)
    (hbranch : ∀ a, a ∈ K → ∀ᶠ z in 𝓝 (a, b), z.2 = b ∨ P z.1 z.2) :
    ∀ a, a ∈ K → Function.uncurry f =ᶠ[𝓝 (a, b)] Function.uncurry g := by
  intro a ha
  refine (hbranch a ha).mono ?_
  intro z hz
  change f z.1 z.2 = g z.1 z.2
  rcases hz with heq | hP
  · simpa only [heq] using hbase z.1
  · exact hcertificate z.1 z.2 hP

end Filter.EventuallyEq

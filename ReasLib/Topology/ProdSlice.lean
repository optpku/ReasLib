/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Constructions.SumProd

/-!
# Local equality on slices of a product

If two functions on a product agree near a point, then at every sufficiently nearby
point their restrictions to the slice fixing the first coordinate agree near the
second coordinate. The restriction uses continuity of the map that pairs the fixed
first coordinate with a variable second coordinate.
-/

public section

open Filter
open scoped Topology

universe u v w

/-- If two functions agree near a point of a product, then at each sufficiently nearby
point they agree near its second coordinate on the slice fixing its first coordinate. -/
theorem Filter.EventuallyEq.eventually_prodSlice
    {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y]
    {f g : X × Y → Z} {x₀ : X × Y}
    (hfg : f =ᶠ[𝓝 x₀] g) :
    ∀ᶠ x in 𝓝 x₀,
      (fun y : Y ↦ f (x.1, y)) =ᶠ[𝓝 x.2] (fun y : Y ↦ g (x.1, y)) := by
  filter_upwards [hfg.eventuallyEq_nhds] with x hx
  have hslice : ContinuousAt (fun y : Y ↦ (x.1, y)) x.2 :=
    continuousAt_const.prodMk continuousAt_id
  exact hx.comp_tendsto hslice

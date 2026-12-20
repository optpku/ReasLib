/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Constructions

/-!
# The topology on a dependent product

The canonical topology on a dependent product is the coarsest topology making every
coordinate projection continuous. Any topology with continuous projections therefore
makes the identity map to the canonical product continuous.
-/

public section

open scoped Topology

namespace Pi

universe u v

/-- The canonical topology on a dependent product is coarsest among the topologies
for which every coordinate projection is continuous. -/
theorem le_topologicalSpace_of_continuous_apply
    {I : Type u} {Ω : I → Type v} [∀ i, TopologicalSpace (Ω i)]
    {τ : TopologicalSpace (∀ i, Ω i)}
    (hτ : ∀ i, Continuous[τ, inferInstance] (fun x : ∀ i, Ω i ↦ x i)) :
    τ ≤ Pi.topologicalSpace := by
  have h : Continuous[τ, Pi.topologicalSpace] id := continuous_pi_iff.mpr hτ
  exact continuous_id_iff_le.mp h

end Pi

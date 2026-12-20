/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ze Yuan, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Topology.DiscreteSubset

/-!
# Fibers of local homeomorphisms

Every fiber of a local homeomorphism is discrete in the subspace topology. If the source is
compact and the target is `T1`, each fiber is closed in the source and hence compact. Compact
discrete fibers are finite.

## References

* J. Peter May, *A Concise Course in Algebraic Topology*, Chapter 3.
-/

public section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

namespace IsLocalHomeomorph

/-- Every fiber of a local homeomorphism is discrete in the subspace topology. -/
theorem discreteTopology_fiber {r : X → Y} (hr : IsLocalHomeomorph r) (z : Y) :
    DiscreteTopology (r ⁻¹' ({z} : Set Y)) := by
  rw [← isDiscrete_iff_discreteTopology]
  exact hr.isLocalHomeomorphOn.isDiscrete_of_image
    (Set.subsingleton_singleton.isDiscrete.mono (Set.image_preimage_subset r {z}))

/-- Compactness of the source and singleton-closedness of the target force the fibers of a local
homeomorphism to be finite. -/
theorem finite_preimage_singleton [CompactSpace X] [T1Space Y] {f : X → Y}
    (hf : IsLocalHomeomorph f) (y : Y) : Set.Finite (f ⁻¹' ({y} : Set Y)) := by
  let s : Set X := f ⁻¹' ({y} : Set Y)
  have hsLocal : IsLocalHomeomorphOn f s := hf.isLocalHomeomorphOn
  have hyDiscrete : IsDiscrete ({y} : Set Y) := Set.subsingleton_singleton.isDiscrete
  have hImageDiscrete : IsDiscrete (f '' s) :=
    hyDiscrete.mono (Set.image_preimage_subset f {y})
  have hsDiscrete : IsDiscrete s := hsLocal.isDiscrete_of_image hImageDiscrete
  have hsClosed : IsClosed s := isClosed_singleton.preimage hf.continuous
  exact hsClosed.isCompact.finite hsDiscrete

end IsLocalHomeomorph

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Order.Filter.Pi
public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.Topology.Instances.Discrete

/-!
# Function spaces indexed by discrete spaces

This module collects the pointwise-topology facts whose extra continuity is caused by a discrete
index or codomain.  The owners are the ordinary Pi types, rather than a chapter-specific space of
self-maps.
-/

@[expose] public section

open Filter
open scoped Topology

universe u v w

namespace Pi

section DiscreteCodomain

variable {ι : Type u} {X : Type v} [TopologicalSpace X] [DiscreteTopology X]

end DiscreteCodomain

section DiscreteDomain

variable {ι : Type u} {X : Type v} [TopologicalSpace ι] [TopologicalSpace X]

/-- A family of functions is continuous once its uncurried action is
continuous. -/
@[stacks 0BMC "continuity of a family from continuity of its action on a discrete space"]
theorem continuous_of_continuous_uncurry_of_discrete {Z : Type w} [TopologicalSpace Z]
    (f : Z → ι → X) (hf : Continuous fun p : Z × ι ↦ f p.1 p.2) : Continuous f := by
  apply continuous_pi
  intro i
  exact hf.comp (continuous_id.prodMk continuous_const)

end DiscreteDomain

section Composition

variable {ι : Type u} {κ : Type v} {X : Type w} [TopologicalSpace κ] [DiscreteTopology κ]
  [TopologicalSpace X]

end Composition

end Pi

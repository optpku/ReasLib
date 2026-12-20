/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Topology.Maps.Proper.UniversallyClosed
public import Mathlib.Topology.SeparatedMap
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Quasi-Proper and Proper Maps

Mathlib owns Bourbaki proper maps as `IsProperMap`.  This leaf adds the
compact-preimage formulation and the pullback-projection bridge used in the
Stacks Project.
-/

@[expose] public section

open Set

universe u v

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
variable {f : X → Y}

/-- Definition 5.17.2 (3): a map is quasi-proper when it is continuous and
pulls compact subsets back to compact subsets. -/
@[stacks 005O "quasi-proper maps preserve compactness under inverse image"]
structure IsQuasiProperMap (f : X → Y) : Prop where
  /-- A quasi-proper map is continuous. -/
  continuous : Continuous f
  /-- Preimages of compact subsets are compact. -/
  isCompact_preimage : ∀ {K : Set Y}, IsCompact K → IsCompact (f ⁻¹' K)

namespace IsProperMap

end IsProperMap


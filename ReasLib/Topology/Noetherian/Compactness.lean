/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/Topology/Noetherian/Retrocompact.lean
-/

module

public import Mathlib.Topology.Constructible
import ReasLib.Tactic.StacksAttribute

/-!
# Compactness Consequences of Noetherianity

Subset-level compactness and retrocompactness consequences of Mathlib's
`TopologicalSpace.NoetherianSpace`.
-/

@[expose] public section

universe u

open Set

add_to_stacks 04ZA "(1)" TopologicalSpace.NoetherianSpace.compactSpace
add_to_ega "0 2.2.4" "first assertion" TopologicalSpace.NoetherianSpace.compactSpace

namespace TopologicalSpace

variable {X : Type u} [TopologicalSpace X]

/-- Lemma 5.12.13: every subset of a Noetherian topological space is retrocompact. -/
@[stacks 04ZA "part (2)"]
theorem NoetherianSpace.isRetrocompact [NoetherianSpace X] (s : Set X) :
    IsRetrocompact s := by
  intro U _ _
  exact NoetherianSpace.isCompact (s ∩ U)

end TopologicalSpace

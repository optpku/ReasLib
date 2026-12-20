/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/Topology/Connected/ConnectedFibres.lean
  StacksCore/Topology/Connected/OpenConnectedFibres.lean
-/

module

public import Mathlib.Topology.Connected.TotallyDisconnected
import ReasLib.Tactic.StacksAttribute

/-! # Connected components of a space with connected fibres -/

@[expose] public section

add_to_stacks 0377 Topology.IsCoinducing.connectedComponentsMap_bijective

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Stacks 0378.** A continuous open map with connected fibres induces a bijection between the
sets of connected components. -/
@[stacks 0378]
theorem IsOpenMap.connectedComponentsMap_bijective
    (f : X → Y) (hf_cont : Continuous f) (hf_open : IsOpenMap f)
    (hf_fib : ∀ y : Y, IsConnected (f ⁻¹' {y})) :
    Function.Bijective (hf_cont.connectedComponentsMap) := by
  have hquot := hf_open.isQuotientMap hf_cont fun y ↦ (hf_fib y).nonempty
  exact hquot.isCoinducing.connectedComponentsMap_bijective hf_fib

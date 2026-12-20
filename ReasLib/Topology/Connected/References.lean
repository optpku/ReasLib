/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/Topology/Connected/Basic.lean
  StacksCore/Topology/Connected/ComponentSpace.lean
  StacksCore/Topology/Connected/Components.lean
  StacksCore/Topology/Connected/Image.lean
  StacksCore/Topology/Connected/LocallyConnected.lean
  StacksCore/Topology/Connected/TotallyDisconnected.lean
  StacksCore/Topology/Profinite/ClopenRefinement.lean
  StacksCore/Topology/Profinite/Limits.lean
-/

module

public import Mathlib.Topology.Category.Profinite.Basic
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Separation.DisjointCover
import ReasLib.Tactic.StacksAttribute

/-! # Stacks Project references for connected components and profinite spaces -/

add_to_stacks 004S "1" ConnectedSpace
add_to_stacks 004S "2" connectedComponent
add_to_stacks 004S "2" isConnected_connectedComponent

add_to_stacks 004T "(1)" IsConnected.closure
add_to_stacks 004T "(2)" isClosed_connectedComponent
add_to_stacks 004T "(3)" IsConnected.subset_connectedComponent
add_to_stacks 004T "(3), (4): uniqueness" connectedComponent_eq
add_to_stacks 004T "(4)" mem_connectedComponent
add_to_stacks 004T "(4): disjointness" connectedComponent_disjoint

add_to_stacks 0376 "the image of a connected set under a continuous map is connected"
  IsConnected.image

add_to_stacks 04MC TotallyDisconnectedSpace
add_to_stacks 04MC totallyDisconnectedSpace_iff_connectedComponent_singleton

add_to_stacks 04MD LocallyConnectedSpace

add_to_stacks 04ME "(1) an open subset of a locally connected space is locally connected"
  IsOpen.locallyConnectedSpace
add_to_stacks 04ME "(2) the connected components are open" isOpen_connectedComponent
add_to_stacks 04ME "in particular, a fundamental system of open connected neighbourhoods"
  LocallyConnectedSpace.open_connected_basis

add_to_stacks 08ZL "π₀(X) is totally disconnected" ConnectedComponents.totallyDisconnectedSpace
add_to_stacks 08ZL "factorization: the induced map on π₀(X)" Continuous.connectedComponentsLift
add_to_stacks 08ZL "factorization: the induced map is continuous"
  Continuous.connectedComponentsLift_continuous
add_to_stacks 08ZL "factorization: the induced map lifts the original one"
  Continuous.connectedComponentsLift_comp_coe

add_to_stacks 08ZZ TopologicalSpace.IsOpenCover.exists_finite_nonempty_disjoint_clopen_cover

add_to_stacks 0ET8 "every small diagram of profinite spaces has a limit in `Profinite`, i.e. its
  limit is again a profinite space" Profinite.hasLimits

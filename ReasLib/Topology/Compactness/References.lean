/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/Topology/Compact/AlexanderSubbase.lean
  StacksCore/Topology/Compact/Baire.lean
  StacksCore/Topology/Compact/ClosedInHausdorff.lean
  StacksCore/Topology/Compact/ClosedPoints.lean
  StacksCore/Topology/Compact/ClosedSubsets.lean
  StacksCore/Topology/Compact/ComponentsHausdorff.lean
  StacksCore/Topology/Compact/FiniteIntersection.lean
  StacksCore/Topology/Compact/Hausdorff.lean
  StacksCore/Topology/Compact/LocallyHausdorff.lean
-/

module

public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.Separation.Basic
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Separation.Regular
import ReasLib.Tactic.StacksAttribute

/-! # Stacks Project references for compactness and the Hausdorff condition -/

add_to_stacks 005C "a closed subset of a quasi-compact space is quasi-compact" IsClosed.isCompact

add_to_stacks 005D "the finite intersection property in a quasi-compact space"
  CompactSpace.iInter_nonempty

add_to_stacks 005E "the case of the whole space, which is closed and assumed nonempty"
  IsClosed.exists_closed_singleton

add_to_stacks 08YB "(1)" IsCompact.isClosed
add_to_stacks 08YB "(2)" SeparatedNhds.of_isCompact_isCompact

add_to_stacks 08YC "a closed subset of a quasi-compact space is quasi-compact" IsClosed.isCompact
add_to_stacks 08YC "a quasi-compact subset of a Hausdorff space is closed" IsCompact.isClosed

add_to_stacks 08ZN "the connected component is the intersection of the clopen neighbourhoods"
  connectedComponent_eq_iInter_isClopen

add_to_stacks 08ZP "the Alexander subbase theorem" compactSpace_generateFrom

add_to_stacks 08ZR "every point of a locally quasi-compact space has a quasi-compact
  neighbourhood" WeaklyLocallyCompactSpace.exists_compact_mem_nhds
add_to_stacks 08ZR "conversely, an R₁ (in particular Hausdorff) space in which every point has a
  quasi-compact neighbourhood is locally quasi-compact"
  WeaklyLocallyCompactSpace.locallyCompactSpace

add_to_stacks 0CQN "a locally quasi-compact Hausdorff space is a Baire space"
  BaireSpace.of_t2Space_locallyCompactSpace
add_to_stacks 0CQN "a countable intersection of dense opens is dense" dense_iInter_of_isOpen_nat

add_to_sga "4 Vbis 4.1.4" "case A ∩ B = ∅" SeparatedNhds.of_isCompact_isCompact

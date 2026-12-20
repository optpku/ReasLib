/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/Topology/ExtremallyDisconnected/Defs.lean
  StacksCore/Topology/ExtremallyDisconnected/DisjointClosures.lean
  StacksCore/Topology/ExtremallyDisconnected/MinimalSubset.lean
  StacksCore/Topology/ExtremallyDisconnected/OpenImage.lean
  StacksCore/Topology/ExtremallyDisconnected/Surjection.lean
-/

module

public import Mathlib.Topology.ExtremallyDisconnected
import ReasLib.Tactic.StacksAttribute

/-! # Stacks Project references for extremally disconnected spaces -/

add_to_stacks 08YI "extremally disconnected spaces" ExtremallyDisconnected
add_to_stacks 08YI "the closure of every open subset is open" ExtremallyDisconnected.open_closure

add_to_stacks 08YJ "images of opens under a map that is onto no proper closed subset"
  image_subset_closure_compl_image_compl_of_isOpen

add_to_stacks 08YK "disjoint open subsets of an extremally disconnected space have disjoint
  closures" ExtremallyDisconnected.disjoint_closure_of_disjoint_isOpen

add_to_stacks 08YL ExtremallyDisconnected.homeoCompactToT2

add_to_stacks 08YM "a minimal quasi-compact subset that still surjects"
  exists_compact_surjective_zorn_subset

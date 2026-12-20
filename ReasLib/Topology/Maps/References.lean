/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/Topology/Limits/Colimits.lean
  StacksCore/Topology/Limits/Nonempty.lean
  StacksCore/Topology/Limits/Tychonoff.lean
  StacksCore/Topology/Maps/Quotient.lean
  StacksCore/Topology/Maps/Strict.lean
  StacksCore/Topology/Proper/Bijection.lean
  StacksCore/Topology/Proper/TubeLemma.lean
  StacksCore/Topology/Proper/UniversallyClosed.lean
  StacksCore/Topology/SeparatedMap.lean
  StacksCore/Topology/Separation/Diagonal.lean
  StacksCore/Topology/Separation/Section.lean
  StacksCore/Topology/Separation/SeparatedBaseChange.lean
  StacksCore/Topology/Separation/SeparatedOfHausdorff.lean
-/

module

public import Mathlib.Topology.Category.TopCat.Limits.Basic
public import Mathlib.Topology.Category.TopCat.Limits.Konig
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Maps.Strict.Basic
public import Mathlib.Topology.Order
public import Mathlib.Topology.SeparatedMap
public import Mathlib.Topology.Separation.Hausdorff
import ReasLib.Tactic.StacksAttribute

/-! # Stacks Project references for maps, limits, separation and properness -/

add_to_stacks 005N "the tube lemma for a product of two quasi-compact subsets"
  generalized_tube_lemma

add_to_stacks 0406 Topology.IsStrictMap
add_to_stacks 0406 Topology.isQuotientMap_iff_isStrictMap_surjective

add_to_stacks 08YD "a continuous map from a quasi-compact space to a Hausdorff space is proper"
  Continuous.isProperMap
add_to_stacks 08YD "proper maps are universally closed" IsProperMap.universally_closed

add_to_stacks 08YE "a continuous bijection out of a quasi-compact space is a homeomorphism"
  isHomeomorph_iff_continuous_bijective

add_to_stacks 08ZE t2_iff_isClosed_diagonal

add_to_stacks 08ZG "a retract of a Hausdorff space is closed" Function.LeftInverse.isClosed_range

add_to_stacks 08ZK "f is continuous for the quotient topology" continuous_coinduced_rng
add_to_stacks 08ZK "the quotient topology is the strongest one making f continuous"
  continuous_iff_coinduced_le
add_to_stacks 08ZK "(2) the opens of the quotient topology" isOpen_coinduced
add_to_stacks 08ZK "(3) the closed sets of the quotient topology" isClosed_coinduced

add_to_stacks 08ZU "Tychonoff's theorem: a product of quasi-compact spaces is quasi-compact"
  Pi.compactSpace

add_to_stacks 0A2R TopCat.nonempty_limitCone_of_compact_t2_cofiltered_system

add_to_stacks 0B1X "the category of topological spaces has colimits" TopCat.topCat_hasColimits
add_to_stacks 0B1X "the forgetful functor to sets commutes with colimits"
  TopCat.forget_preservesColimits

add_to_stacks 0CY1 IsSeparatedMap
add_to_stacks 0CY1 isSeparatedMap_iff_isClosedMap

add_to_stacks 0CY2 "(3) distinct points in a fibre have disjoint open neighbourhoods"
  IsSeparatedMap
add_to_stacks 0CY2 "(1) ↔ (3): the canonical map X → X ×_Y X is closed"
  isSeparatedMap_iff_isClosedMap
add_to_stacks 0CY2 "(2) ↔ (3): the diagonal is closed in X ×_Y X"
  isSeparatedMap_iff_isClosed_diagonal

add_to_stacks 0CY3 T2Space.isSeparatedMap

add_to_stacks 0CY4 "the base change of a separated map is separated" IsSeparatedMap.pullback

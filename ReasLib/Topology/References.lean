/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/Topology/Bases.lean
  StacksCore/Topology/Constructible/Boolean.lean
  StacksCore/Topology/Defs/Induced.lean
  StacksCore/Topology/Jacobson/FinitelyManyClosedPoints.lean
  StacksCore/Topology/NowhereDense/ClosedEmbedding.lean
  StacksCore/Topology/NowhereDense/Defs.lean
  StacksCore/Topology/NowhereDense/Subspace.lean
  StacksCore/Topology/Specialization/ImageStable.lean
  StacksCore/Topology/Specialization/LiftingBaseChange.lean
  StacksCore/Topology/Specialization/StableSets.lean
  StacksCore/Topology/Specialization/UnionOfClosed.lean
  StacksCore/Topology/Stratification/LocallyFiniteFamily.lean
-/

module

public import Mathlib.Topology.Bases
public import Mathlib.Topology.Constructible
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Topology.Defs.Induced
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.Inseparable
public import Mathlib.Topology.JacobsonSpace
public import Mathlib.Topology.LocallyFinite
public import Mathlib.Topology.Order
import ReasLib.Tactic.StacksAttribute

/-! # Stacks Project references for subspaces, specialization and constructible sets -/

add_to_stacks 004P TopologicalSpace.IsTopologicalBasis
add_to_stacks 004P TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
add_to_stacks 004P TopologicalSpace.IsTopologicalBasis.isOpen_iff

add_to_stacks 005H "a finite union of constructible sets is constructible"
  Topology.IsConstructible.iUnion
add_to_stacks 005H "a finite intersection of constructible sets is constructible"
  Topology.IsConstructible.iInter
add_to_stacks 005H "the complement of a constructible set is constructible"
  Topology.IsConstructible.compl

add_to_stacks 0062 "(1)" IsClosed.stableUnderSpecialization
add_to_stacks 0062 "(2)" IsOpen.stableUnderGeneralization
add_to_stacks 0062 "(3)" stableUnderGeneralization_compl_iff

add_to_stacks 0064 "specializations lift along a composition" SpecializingMap.comp
add_to_stacks 0064 "generalizations lift along a composition" GeneralizingMap.comp

add_to_stacks 0065 "(1) the image is stable under specialization"
  SpecializingMap.stableUnderSpecialization_image
add_to_stacks 0065 "(2) the image is stable under generalization"
  GeneralizingMap.stableUnderGeneralization_image

add_to_stacks 03HN "the interior of a subset" interior
add_to_stacks 03HN "a nowhere dense subset" IsNowhereDense

add_to_stacks 03HQ "for an inducing map" Topology.IsInducing.isNowhereDense_image

add_to_stacks 03J0 "nowhere dense subsets of a subspace" IsNowhereDense.image_val

add_to_stacks 0406 "2, defined as surjective + coinducing" Topology.IsQuotientMap

add_to_stacks 07JU "a finite Jacobson space is discrete"
  instDiscreteTopologyOfFiniteOfJacobsonSpace
add_to_stacks 07JU "a Jacobson space with finitely many closed points is discrete"
  JacobsonSpace.discreteTopology

add_to_stacks 08ZI TopologicalSpace.generateFrom
add_to_stacks 08ZI TopologicalSpace.isTopologicalBasis_of_subbasis

add_to_stacks 0BDS "a locally finite collection of subsets" LocallyFinite

add_to_stacks 0EES "stable under specialization iff a union of closed sets"
  stableUnderSpecialization_iff_exists_sUnion_eq

add_to_ega "0 9.1.2" "finite unions" Topology.IsConstructible.iUnion

add_to_ega "IV 5.9.1" "Z = union of closeds" stableUnderSpecialization_iff_exists_sUnion_eq

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion

/-!
# Finite quotients for topological profinite completion

For a group `G` with a topology, this file defines the category of open normal subgroups
of finite index. Each such subgroup `H` gives a finite group `G ⧸ H`, and an inclusion
`H ≤ K` induces the canonical quotient homomorphism `G ⧸ H → G ⧸ K`. These are the
objects and transition maps for the finite quotients used in topological profinite completion.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace CategoryTheory

/-- Open normal subgroups of finite index, used to index the topology-sensitive profinite
completion of a topological group. -/
abbrev OpenFiniteIndexNormalSubgroup (G : Type u) [Group G] [TopologicalSpace G] :=
  ObjectProperty.FullSubcategory
    (fun H : OpenNormalSubgroup G ↦ H.toSubgroup.FiniteIndex)

namespace OpenFiniteIndexNormalSubgroup

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- An object of `OpenFiniteIndexNormalSubgroup G` supplies the finite-index instance for its
underlying subgroup. -/
instance instFiniteIndex (H : OpenFiniteIndexNormalSubgroup G) : H.obj.toSubgroup.FiniteIndex :=
  H.property

/-- The underlying open normal subgroup. -/
abbrev toOpenNormalSubgroup (H : OpenFiniteIndexNormalSubgroup G) : OpenNormalSubgroup G := H.obj

/-- The finite quotient attached to an open finite-index normal subgroup. -/
def quotient (H : OpenFiniteIndexNormalSubgroup G) : FiniteGrp.{u} :=
  FiniteGrp.of (G ⧸ H.obj.toSubgroup)

/-- The quotient map induced by an inclusion of open finite-index normal subgroups. -/
def quotientMap {H K : OpenFiniteIndexNormalSubgroup G} (f : H ⟶ K) :
    quotient H ⟶ quotient K :=
  FiniteGrp.ofHom (QuotientGroup.map _ _ (MonoidHom.id G) f.hom.le)

end OpenFiniteIndexNormalSubgroup

namespace TopologicalProfiniteCompletion

variable (G : Type u) [Group G] [TopologicalSpace G]

end TopologicalProfiniteCompletion

end CategoryTheory

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Topology.Algebra.Group.Quotient
public import ReasLib.Algebra.GroupAction.Transitivity

/-!
# The orbit category of a group

The objects of `OrbitCategory G` are indexed by subgroups `H` of `G`. The object
indexed by `H` represents the left coset space `G ⧸ H` with its transitive
left `G`-action. Morphisms are equivariant maps of these coset spaces, with
identity and composition inherited from equivariant maps.

When `G` has a topology, the coset spaces also carry the quotient topology.
-/

@[expose] public section

universe u

namespace CategoryTheory

/-- The objects of the orbit category of a group `G` are the transitive coset `G`-sets
`G ⧸ H`, indexed by subgroups `H` of `G`. Each subgroup labels a distinct object. -/
def OrbitCategory (G : Type u) [Group G] : Type u :=
  ULift.{0} (Subgroup G)

notation "O(" G ")" => OrbitCategory G

namespace OrbitCategory

variable {G : Type u} [Group G]

/-- The orbit object corresponding to the left cosets of a subgroup. -/
def ofSubgroup (H : Subgroup G) : O(G) :=
  ULift.up H

/-- The subgroup indexing an orbit object. -/
def toSubgroup (H : O(G)) : Subgroup G :=
  ULift.down H

attribute [coe] toSubgroup

/-- The subgroup indexing the orbit object of `H` is `H`. -/
@[simp]
theorem toSubgroup_ofSubgroup (H : Subgroup G) : (ofSubgroup H).toSubgroup = H :=
  rfl

/-- The orbit object of an object's underlying subgroup is the original object. -/
@[simp]
theorem ofSubgroup_toSubgroup (H : O(G)) : ofSubgroup H.toSubgroup = H :=
  rfl

/-- The underlying subgroup determines an orbit object. -/
theorem toSubgroup_injective : Function.Injective (toSubgroup (G := G))
  | ⟨_⟩, ⟨_⟩, rfl => rfl

/-- Orbit objects with equal underlying subgroups are equal. -/
@[ext (iff := false)]
theorem ext {H K : O(G)} (h : H.toSubgroup = K.toSubgroup) : H = K :=
  toSubgroup_injective h

/-- Equality of orbit objects is equivalent to equality of their underlying subgroups. -/
theorem ext_iff {H K : O(G)} : H = K ↔ H.toSubgroup = K.toSubgroup :=
  ⟨congrArg toSubgroup, ext⟩

/-- An orbit object coerces to its underlying subgroup. -/
instance instCoeTCSubgroup : CoeTC O(G) (Subgroup G) :=
  ⟨toSubgroup⟩

/-- The quotient indexed by an orbit object is the left coset space of its subgroup. -/
instance instHasQuotient : HasQuotient G O(G) :=
  ⟨fun H ↦ G ⧸ H.toSubgroup⟩

/-- The map from the group to an orbit object's coset space sends an element to its left coset. -/
instance instCoeTCQuotient (H : O(G)) : CoeTC G (G ⧸ H) :=
  ⟨QuotientGroup.mk⟩

/-- The group acts on an orbit object's coset space by left multiplication. -/
instance instMulActionQuotient (H : O(G)) : MulAction G (G ⧸ H) :=
  MulAction.quotient G H.toSubgroup

/-- The left action on an orbit object's coset space is pretransitive. -/
instance instIsPretransitiveQuotient (H : O(G)) : MulAction.IsPretransitive G (G ⧸ H) :=
  MulAction.isPretransitive_quotient G H.toSubgroup

/-- A topology on the group induces the quotient topology on an orbit object's coset space. -/
instance instTopologicalSpaceQuotient (H : O(G)) [TopologicalSpace G] :
    TopologicalSpace (G ⧸ H) :=
  QuotientGroup.instTopologicalSpace H.toSubgroup

/-- Membership in an orbit object is membership in its underlying subgroup. -/
instance instSetLike : SetLike O(G) G where
  coe H := H.toSubgroup.carrier
  coe_injective := SetLike.coe_injective.comp toSubgroup_injective

/-- The elements of an orbit object satisfy the subgroup closure laws. -/
instance instSubgroupClass : SubgroupClass O(G) G where
  mul_mem {H} := H.toSubgroup.mul_mem
  one_mem H := H.toSubgroup.one_mem
  inv_mem {H} := H.toSubgroup.inv_mem

/-- Orbit objects are ordered by inclusion of their underlying subgroups. -/
instance instPartialOrder : PartialOrder O(G) :=
  .ofSetLike O(G)

/-- Morphisms in the orbit category are the `G`-equivariant maps between the quotient `G`-sets,
with the usual identity and composition of equivariant maps. -/
instance instCategory : Category.{u} O(G) where
  Hom H K := G ⧸ H →[G] G ⧸ K
  id _ := MulActionHom.id G
  comp f g := MulActionHom.comp g f
  id_comp f := MulActionHom.comp_id f
  comp_id f := MulActionHom.id_comp f
  assoc f g h := (MulActionHom.comp_assoc h g f).symm

end OrbitCategory

/-- The quotient action of every orbit object is transitive. -/
theorem orbitCategory_obj_isTransitive (G : Type u) [Group G] (H : O(G)) :
    MulAction.IsTransitive G (G ⧸ H) :=
  MulAction.isTransitive_iff_nonempty_pretransitive.mpr
    ⟨⟨((1 : G) : G ⧸ H)⟩, OrbitCategory.instIsPretransitiveQuotient H⟩

end CategoryTheory

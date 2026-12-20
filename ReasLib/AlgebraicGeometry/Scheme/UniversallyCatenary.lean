/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import ReasLib.Topology.Catenary

/-!
# Universally catenary schemes

A locally Noetherian scheme is universally catenary if the underlying space of
every scheme locally of finite type over it is catenary. In such a space, each
interval between comparable irreducible closed subsets has finite relative
codimension, and all maximal chains in that interval have the same length.

Applying the defining condition to the identity morphism gives catenarity of the
base scheme itself.
-/

@[expose] public section

namespace AlgebraicGeometry

universe u

open TopologicalSpace

/-- A scheme is universally catenary if it is locally Noetherian and every scheme locally of
finite type over it is catenary. -/
class UniversallyCatenary (S : Scheme.{u}) : Prop extends IsLocallyNoetherian S where
  /-- Every scheme locally of finite type over a universally catenary scheme is catenary. -/
  catenarySpace_of_locallyOfFiniteType {X : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f] :
    CatenarySpace X

/-- The underlying topological space of a universally catenary scheme is catenary. -/
instance instCatenarySpaceOfUniversallyCatenary (S : Scheme.{u}) [h : UniversallyCatenary S] :
    CatenarySpace S :=
  h.catenarySpace_of_locallyOfFiniteType (CategoryTheory.CategoryStruct.id S)

end AlgebraicGeometry

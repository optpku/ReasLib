/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Topology.Sober
public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.Principal
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.PointClosure.Finiteness
public import ReasLib.Topology.Specialization.Dimension
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.DimensionFunction
public import ReasLib.AlgebraicGeometry.AlgebraicCycle.Fundamental
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.AssociatedCycle

/-!
# Relative dimensions of irreducible components

For a quasi-compact scheme locally of finite type over a universally catenary base
with a dimension function, `relativeDimensionDegrees` is the finite set of values
of the induced dimension function at the generic points of the irreducible
components. It records the component degrees for the grading of relative Chow
groups.
-/

@[expose] public section

open CategoryTheory
open scoped BigOperators DirectSum TensorProduct Topology

noncomputable section

universe u

namespace AlgebraicGeometry.ChowGroup

/-- Relative dimensions of generic points of a quasi-compact locally finite-type scheme. -/
noncomputable def relativeDimensionDegrees {S : Scheme.{u}} [UniversallyCatenary S]
    (δ : S → ℤ) [IsDimensionFunction δ] (X : Over S) [LocallyOfFiniteType X.hom]
    [CompactSpace X.left] : Finset ℤ :=
  let hNoeth : IsNoetherian X.left :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian X.hom }
  (genericPoints.finite
      (@finite_irreducibleComponents_of_isNoetherian X.left hNoeth)).toFinset.image
    (X.hom.relativeDimensionFunction δ)

end AlgebraicGeometry.ChowGroup

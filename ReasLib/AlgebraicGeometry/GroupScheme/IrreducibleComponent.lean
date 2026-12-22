/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.Reduced
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.IrreducibleComponent
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Galois.Closeds
public import Mathlib.FieldTheory.IsSepClosed
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.IrreducibleComponents
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Over
public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.IrreducibleComponent
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Factorization
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Local

/-!
# An irreducible component through the identity

For a group scheme over a field `k`, the identity section sends the unique point
of `Spec k` to the identity point of the underlying scheme. This module chooses
an irreducible component through that point and proves that it contains the
identity.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open CategoryTheory.MonoidalCategory CategoryTheory.MonObj
open CategoryTheory.CartesianMonoidalCategory

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k]

noncomputable section

/-- The irreducible component of a group scheme selected by its identity point. -/
def identityIrreducibleComponent (G : SchemeOverField k) [GrpObj G] :
    irreducibleComponents G.left :=
  ⟨irreducibleComponent (η[G].left (IsLocalRing.closedPoint k)),
    irreducibleComponent_mem_irreducibleComponents (η[G].left (IsLocalRing.closedPoint k))⟩

/-- The identity point belongs to the selected irreducible component. -/
theorem identity_mem_identityIrreducibleComponent
    (G : SchemeOverField k) [GrpObj G] :
    η[G].left (IsLocalRing.closedPoint k) ∈ (identityIrreducibleComponent G : Set G.left) :=
  mem_irreducibleComponent

end

end AlgebraicGeometry.GroupScheme

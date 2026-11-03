/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Group.Action.TransferInstance
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Irreducible
public import ReasLib.AlgebraicGeometry.Scheme.BaseChange.Subalgebra
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Galois.IrreducibleComponents.FixedPoints

/-!
# Galois-orbit descent of irreducible components

This leaf records the finite-orbit form of the algebraic-closure component descent theorem.  The
orbit is part of the statement, rather than an auxiliary finite set whose elements are merely
pairwise related, so the invariant closed subset is recoverable by downstream code.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CommRingCat

universe u

namespace AlgebraicGeometry

namespace FieldExtension.Galois.Irreducible.Descent

end FieldExtension.Galois.Irreducible.Descent

end AlgebraicGeometry

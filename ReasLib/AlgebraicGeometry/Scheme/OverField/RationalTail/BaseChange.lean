/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Limits
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Over
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.IrreducibleComponents
public import ReasLib.AlgebraicGeometry.Scheme.OverField.RationalTail

/-!
# Base-change tools for rational tails

This module re-exports the constructions for rational tail components and their
intersections with the complementary closure. It brings these together with
pullback along a field extension, the projection to the original scheme, and
the induced correspondence on irreducible components under geometric
irreducibility of the base morphism.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField.RationalTail

namespace BaseChangeDecomposition

end BaseChangeDecomposition

end AlgebraicGeometry.SchemeOverField.RationalTail

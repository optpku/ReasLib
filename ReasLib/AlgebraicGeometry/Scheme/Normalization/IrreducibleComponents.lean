/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.IrreducibleComponent
public import ReasLib.AlgebraicGeometry.Scheme.GenericPoints.FiniteComponents.Irreducible
public import ReasLib.AlgebraicGeometry.Scheme.Normalization.FiniteComponents

/-!
# Normalization and irreducible components

The normalization of a scheme with locally finite irreducible components is the coproduct of
the normalizations of its reduced irreducible-component subschemes.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

noncomputable section

end

end AlgebraicGeometry.Scheme

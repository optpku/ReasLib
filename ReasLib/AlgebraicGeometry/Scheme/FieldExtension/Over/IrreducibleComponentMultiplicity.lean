/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.CharP.Defs
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Over.Algebraic
public import ReasLib.AlgebraicGeometry.Scheme.IrreducibleComponent.Multiplicity


/-!
# Field extensions and multiplicities of irreducible components

This module re-exports algebraic field extension APIs for schemes over a field and
Mathlib's characteristic API. It also re-exports the multiplicity of an irreducible
component of a locally Noetherian scheme, defined as the length of the local ring
at the component's generic point.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.SchemeOverField

end AlgebraicGeometry.SchemeOverField

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.IrreducibleComponent
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Galois.Closeds.Descent
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Galois.IrreducibleComponents
public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.IrreducibleCriteria

/-!
# Fixed irreducible components under a Galois action

This module characterizes the irreducible components fixed by the opposite-Galois action on a
separable-closure base change.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry

namespace FieldExtension.Galois.Irreducible

end FieldExtension.Galois.Irreducible

end AlgebraicGeometry

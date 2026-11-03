/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.IrreducibleCriteria

@[expose] public section

open CategoryTheory

universe u

/- Lemma 33.8.9: a scheme over a field is geometrically irreducible if and only if every finite
separable base change is irreducible, if and only if its base change to a chosen separable
algebraic closure is irreducible. -/


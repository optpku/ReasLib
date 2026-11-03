/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.IrreducibleCriteria
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

/- Definition 33.8.1: a scheme over a field is geometrically irreducible exactly when its base
change along every field extension is irreducible. -/


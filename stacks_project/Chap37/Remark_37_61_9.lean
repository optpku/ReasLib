/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Perfect.DualNumberCounterexample
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

/- Remark 37.61.9: over a field, a morphism between schemes perfect over the base need not
be perfect; the residue-induced morphism from the point to its dual-number thickening is
the unique morphism over the base and gives a counterexample. -/


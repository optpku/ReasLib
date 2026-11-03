/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Dualizing.CohenMacaulay
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open RingedSpace.ModuleDerived

universe u

/- Lemma 48.23.1: A locally Noetherian scheme with a dualizing complex is
Cohen-Macaulay exactly when the complex is locally concentrated in one degree; the
stalkwise criterion, openness of the Cohen-Macaulay locus, its Cohen-Macaulay open
subscheme, and the connected shift conclusion also hold. -/


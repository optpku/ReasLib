/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType.SchemeTheoreticDensity

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

/- Lemma 37.24.4: if an open subscheme is scheme-theoretically dense on the generic fiber of a
finite-type morphism to an irreducible scheme, then it is scheme-theoretically dense on every
fiber over some nonempty open subscheme of the target. -/


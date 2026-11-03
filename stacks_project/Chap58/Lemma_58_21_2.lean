/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Morphism.Etale.Purity
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

/- Lemma 58.21.2: for a flat morphism `f : X ⟶ Y` of locally Noetherian schemes,
if `f` is finite-type quasi-finite at `x`, `x` is not a generic point of an
irreducible component of `X`, and `f` is unramified at every codimension-one
specialization of `x`, then `f` is étale at `x`. -/


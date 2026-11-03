/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.AffineOpen.FiniteComponents

@[expose] public section

open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

/- Lemma 33.42.6: let `X` be a scheme and let `T ⊆ X` be a finite set of points. Assume `X`
has finitely many irreducible components and that, for every irreducible component `Z`, the
inverse image of `T` in the reduced induced closed subscheme on `Z` is contained in an affine
open of that component subscheme. Then there exists an affine open subscheme of `X`
containing `T`. -/


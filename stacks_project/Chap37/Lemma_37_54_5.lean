/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.SchemeTheoreticImage.Stratification

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

/- Lemma 37.54.5: if `S` is quasi-compact and quasi-separated and `X` and `Y` are
finitely presented over `S`, then `S` has a finite descending stratification, beginning with a
thickening and ending in the empty closed subscheme, on whose strata formation of the
scheme-theoretic image of `f` commutes with every base change. -/


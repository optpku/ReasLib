/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.ChernCharacter.Tensor

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped BigOperators MonoidalCategory

universe u

/- Lemma 42.45.3 (1): the degree-`n` component of the Chern character of a tensor product
is the convolution of the components of the Chern characters of its factors. -/

/- Lemma 42.45.3 (2): the degree-`n` Newton value of a tensor product is the binomial
convolution of the Newton values of its factors in `Aⁿ(X)`. -/


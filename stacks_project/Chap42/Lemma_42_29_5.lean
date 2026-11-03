/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.ChowGroup.Gysin.AssociatedCycle

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

/- Lemma 42.29.5 (1): Gysin pullback of the degree-`k + 1` cycle of a closed
subscheme is the degree-`k` cycle of its scheme-theoretic intersection with the zero
scheme, provided that intersection is an effective Cartier divisor. -/

/- Lemma 42.29.5 (2): if multiplication by `s` is injective on a coherent module
`ℱ`, then Gysin pullback of its degree-`k + 1` associated cycle is the degree-`k`
associated cycle of its pullback to the zero scheme. -/

end AlgebraicGeometry.Scheme.Modules

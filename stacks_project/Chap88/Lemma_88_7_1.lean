/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.RingTheory.Extension.Presentation.Jacobian.Cotangent

@[expose] public section

open CategoryTheory
open scoped DerivedExt

universe u v

namespace Algebra.Presentation

/- Lemma 88.7.1 (1): for a presentation `P` of `B` over `A` on `n` variables and
`m` relations with `m ≤ n`, the image in `B` of the leading `m × m` Jacobian
determinant annihilates `Ext¹_B(NL{B⁄A}, N)` for every `B`-module `N`. -/

/- Lemma 88.7.1 (2): if `n = m`, then multiplication by the leading Jacobian
determinant is zero on `NL{B⁄A}` in `D(B)`. -/

end Algebra.Presentation

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowGroup.ExteriorProduct.RationalEquivalence
public import ReasLib.AlgebraicGeometry.Scheme.Variety
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry

variable {K : Type u} [Field K]
variable (X Y : SchemeOverField K) [Variety X] [Variety Y]
variable (r s : ℤ)

/- Lemma 43.18.1: for varieties `X` and `Y`, if either cycle `α` on `X` or cycle
`β` on `Y` is rationally equivalent to zero, then their exterior product is rationally
equivalent to zero on `X ⨯ Y`. -/

end AlgebraicGeometry

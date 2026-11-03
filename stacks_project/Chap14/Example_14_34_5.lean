/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.CommRingCat.PolynomialResolution.AlternatingFace
import StacksCheckRecall

@[expose] public section

/-!
@stack 08NA

# Example 14.34.5

The polynomial `A`-algebra resolution is the evaluated comonad resolution on `Under A`.  Its
canonical owner and its set/module views live in `CommRingCat.Under.PolynomialResolution`; this
file is a source-facing recall block.
-/

open CategoryTheory
open CategoryTheory.CommRingCat.Under.PolynomialResolution
open Under

universe u

noncomputable section

namespace CategoryTheory.CommRingCat.Under.PolynomialResolution

variable (A : CommRingCat.{u})
variable (B : Under A)

/- Example 14.34.5: the augmented polynomial resolution and its evaluated views. -/

end CategoryTheory.CommRingCat.Under.PolynomialResolution

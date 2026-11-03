/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.LocalizedModule.Away.Gluing.BeauvilleLaszlo.Regular

import StacksCheckRecall

/-!
# Principal-adic glueing along a nonzerodivisor

The reusable regularity and glueing-pair statements are owned by
`ReasLib.Algebra.Module.LocalizedModule.Away.Gluing.BeauvilleLaszlo.Regular`.

@stack 0BNS
-/

universe u

open scoped nonZeroDivisors

section

variable {R : Type u} [CommRing R] (f : R) (hf : f ∈ nonZeroDivisors R)

-- The image of `f` remains a nonzerodivisor in the `(f)`-adic completion.

-- Remark 15.91.7: consequently, the completion and localization form a glueing pair.

end

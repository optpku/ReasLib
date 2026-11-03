/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.BerthelotOgus.Eta.Int

/-!
# Integer-indexed eta homology comparison

The divided-coordinate model identifies the class of a cycle in `K` with the class of the same
cycle in `eta f K`.  In the localization presentation of `eta`, this is the usual degree-`i`
scaling map; keeping divided coordinates makes the owner uniform for every `i : ℤ`.
@stack 0F7P
-/

@[expose] public section

open CategoryTheory
open HomologicalComplex
open scoped nonZeroDivisors

noncomputable section

universe u v

namespace CochainComplex.BerthelotOgus.Int

variable {A : Type u} [CommRing A]

end CochainComplex.BerthelotOgus.Int

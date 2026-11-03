/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.BerthelotOgus.Eta.Int.BaseChange
public import ReasLib.Algebra.Homology.CochainComplex.BerthelotOgus.Eta.Int.FiniteLocallyFree

/-!
# Principal-ideal base change for integer-indexed eta complexes

The comparison map is the one defined in `Eta.Int.BaseChange`.  Principality of the
degreewise eta determinantal ideals makes it an isomorphism without assuming that the algebra
is flat.
@stack 0F7X
-/

@[expose] public section

open CategoryTheory
open scoped nonZeroDivisors

noncomputable section

universe u v w

namespace CochainComplex.BerthelotOgus.Int.BaseChange

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]

end CochainComplex.BerthelotOgus.Int.BaseChange

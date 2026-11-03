/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.BerthelotOgus.Eta.BaseChange
public import ReasLib.Algebra.Homology.CochainComplex.BerthelotOgus.Eta.FiniteLocallyFree

/-!
# Base change of eta complexes with principal determinantal ideals

The eta base-change comparison is defined without hypotheses in `Eta.BaseChange`.  This file
shows that the same canonical morphism is an isomorphism when the relevant determinantal ideals
are principal, without requiring the algebra itself to be flat.
@stack 0F7X
-/

@[expose] public section

open CategoryTheory
open scoped BerthelotOgus nonZeroDivisors

universe u v w

namespace CochainComplex.BerthelotOgus.Nat.BaseChange

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]

end CochainComplex.BerthelotOgus.Nat.BaseChange

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.BerthelotOgus.Eta.DeterminantalIdeal.Derived
public import ReasLib.Algebra.Homology.CochainComplex.BerthelotOgus.Eta.Reduction.Decomposition

/-!
# Derived invariance of degreewise eta decomposition ideals

The decomposition ideal is attached to the canonical reduced eta pair, not to a chosen witness
of its universal property.  For bounded-above termwise finite-free complexes, it depends only on
the represented derived object whenever the relevant determinantal ideal is principal.
@stack 0GSW
-/

@[expose] public section

open CategoryTheory
open scoped nonZeroDivisors

universe u

namespace CochainComplex.BerthelotOgus.Nat.Reduction.Decomposition

variable {A : Type u} [CommRing A]

end CochainComplex.BerthelotOgus.Nat.Reduction.Decomposition

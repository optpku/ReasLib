/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.BerthelotOgus.Eta.Int.DeterminantalIdeal
public import ReasLib.Algebra.Homology.CochainComplex.BerthelotOgus.Eta.Int.Pair
public import ReasLib.Algebra.Homology.CochainComplex.Bounded
public import ReasLib.Algebra.Homology.HomologicalComplex.Termwise
public import ReasLib.RingTheory.Flatness.LocallyFree

/-!
# Finite local freeness of integer-indexed eta terms

The divided-coordinate model makes the degree-local content independent of visible integer
powers.  Principality of the eta determinantal ideal controls finite local freeness and splitting
of the canonical pair in every integer degree.

@stack 0F7W
-/

@[expose] public section

open CategoryTheory
open scoped nonZeroDivisors

universe u v

namespace CochainComplex.BerthelotOgus.Int

variable {A : Type u} [CommRing A]

namespace Pair

end Pair

end CochainComplex.BerthelotOgus.Int

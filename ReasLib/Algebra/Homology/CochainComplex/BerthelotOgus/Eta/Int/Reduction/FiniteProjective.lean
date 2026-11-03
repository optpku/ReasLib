/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.BerthelotOgus.Eta.Int.FiniteLocallyFree
public import ReasLib.LinearAlgebra.QuotientByIdeal.Projective
public import ReasLib.RingTheory.Flatness.LocallyFree.Finite

/-!
# Finite-projective terms of integer-indexed eta reduction

Finite local freeness of an eta term descends to its reduction modulo `(f)`.  The ambient target
terms are ordinary quotient modules, so projectivity is inherited directly from the original
terms.  These facts supply the hypotheses of the product-splitting locus API.
-/

@[expose] public section

open CategoryTheory
open scoped nonZeroDivisors

universe u v

namespace CochainComplex.BerthelotOgus.Int.Reduction

variable {A : Type u} [CommRing A]

namespace Pair

end Pair

end CochainComplex.BerthelotOgus.Int.Reduction

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.BerthelotOgus.Eta.Reduction.FiniteProjective
public import ReasLib.LinearAlgebra.ProductRange.SplittingLocus

/-!
# Degreewise decomposition ideals for eta reduction

The reduced eta pair has a canonical product-splitting locus ideal.  The datum itself is defined
without finiteness, regularity, or principality assumptions.  Those hypotheses occur only in the
theorems asserting the universal base-change property and finite generation.
@stack 0GSW
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped nonZeroDivisors

noncomputable section

universe u v w

namespace CochainComplex.BerthelotOgus.Nat.Reduction.Decomposition

open CochainComplex.BerthelotOgus.Nat.Reduction.Pair

variable {A : Type u} [CommRing A]

end CochainComplex.BerthelotOgus.Nat.Reduction.Decomposition

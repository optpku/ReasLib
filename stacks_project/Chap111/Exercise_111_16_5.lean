/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.MvPolynomial.MatrixProduct
import StacksCheckRecall

/-!
Irreducible components of the `2 × 2` matrix-product locus as closed subsets of
`Spec(A)`, for `A` the ambient polynomial ring on the entries of `(X, Y)`.
-/

@[expose] public section

universe u

noncomputable section

/- Exercise 111.16.5 -/

/- The product-relation zero locus is the union of the three ambient matrix-product loci. -/


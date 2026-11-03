/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.CommRingCat.PolynomialResolution.Contraction.UnderlyingSet
public import ReasLib.Algebra.Category.CommRingCat.PolynomialResolution.Contraction.FreeResolution
import StacksCheckRecall

@[expose] public section

/-!
@stack 08NE

# Polynomial resolutions and their explicit contractions

This file is the source-facing facade for Example 14.34.8.  The reusable owner, its
underlying-set contraction, and the free-object contraction live in
`ReasLib.Algebra.Category.CommRingCat.PolynomialResolution`.
-/

open CategoryTheory
open Opposite
open scoped Simplicial

universe u

noncomputable section

namespace CategoryTheory.CommRingCat.Under.PolynomialResolution

variable (A : CommRingCat.{u}) (B : Under A) (E : Type u)
variable (n : ℕ) (b : B.right) (e : E)

/- Example 14.34.8 (1): after forgetting to sets, the augmentation of the polynomial
resolution is a simplicial homotopy equivalence. -/

/- Example 14.34.8 (2): its canonical unit-induced inverse is given degreewise by iterated
brackets and is a strict section of the augmentation. -/

/- Example 14.34.8 (3): on a free `A`-algebra, the augmentation is already a simplicial homotopy
equivalence before forgetting the algebra structure. -/

/- Example 14.34.8 (4): the structured inverse brackets every polynomial generator in each
simplicial degree and is a strict section of the augmentation. -/

/- The categorical generator is the polynomial variable under the canonical free-algebra
comparison, so the same formula has the source's polynomial presentation. -/

end CategoryTheory.CommRingCat.Under.PolynomialResolution

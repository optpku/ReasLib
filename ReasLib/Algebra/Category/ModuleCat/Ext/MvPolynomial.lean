/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Ext.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs
public import ReasLib.RingTheory.Sequence.Koszul.MvPolynomial

/-!
# Ext and the Koszul sequence over a polynomial ring

This module re-exports the Ext API for modules and the augmented Koszul sequence
on the two variables of `k[x, y]` over a field `k`. The sequence uses the column
`(y, -x)`, the row `(x, y)`, and the quotient map to `k[x, y] ⧸ (x, y)`.
The imports also provide the multivariate polynomial ring, `finrank`, and
module finiteness.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory MvPolynomial

namespace MvPolynomial

end MvPolynomial

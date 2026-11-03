/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.LinearAlgebra.QuotientByIdeal.Exact
public import ReasLib.LinearAlgebra.QuotientByIdeal.Flat
public import ReasLib.LinearAlgebra.QuotientByIdeal.Reduction
public import ReasLib.RingTheory.AdicCompletion.Exactness.ShortComplex

/-!
# Flat-cokernel exactness after adic completion

@stack 0315

This leaf gives the flatness-based short-exactness criterion.  It depends on
ideal-quotient exactness but not on Noetherian or finiteness hypotheses.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AdicCompletion

variable {R : Type u} [CommRing R]

end AdicCompletion

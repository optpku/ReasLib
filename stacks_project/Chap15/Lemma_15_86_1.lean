/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex.BaseChange.Derived
import StacksCheckRecall

/-!
# Lemma 15.86.1

@stack 0FUY
-/

@[expose] public section

open Algebra
open CategoryTheory ComplexShape DerivedCategory.TStructure
open scoped DerivedTensorWithAlgebra NaiveCotangent

universe u

/- Lemma 15.86.1 (1) (0FUY): the canonical derived-to-underived base-change map for
`NL{S⁄R}` has target in degrees `≥ -1` and becomes an isomorphism after applying `τ≥-1`. -/

/- Lemma 15.86.1 (2) (0FUY): the same target concentration and truncation-isomorphism statement
holds for the naive cotangent complex of every chosen presentation. -/

end

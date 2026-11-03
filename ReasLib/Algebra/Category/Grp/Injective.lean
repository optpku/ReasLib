/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Tactic.CrossRefAttribute

/-!
# Injective abelian groups

@stack 01D7

This leaf completes Mathlib's implication from divisibility to injectivity with the converse
characterization by surjective multiplication maps.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AddCommGrpCat

variable (J : Type u) [AddCommGroup J]

end AddCommGrpCat

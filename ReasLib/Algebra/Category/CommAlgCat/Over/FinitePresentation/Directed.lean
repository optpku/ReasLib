/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Category.Preorder
public import ReasLib.Algebra.Category.CommAlgCat.Over.FinitePresentation
import Mathlib.CategoryTheory.Presentable.Directed
import Mathlib.Tactic.CrossRefAttribute

/-!
# Directed systems of finitely presented algebras

Every commutative algebra is a directed colimit of finitely presented algebras.  For a finite-type
target, the system may be chosen with surjective transition maps.  The index universe matches the
selected over-category, while the rings themselves need not live in the same universe.

@stack 00QN
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CommAlgCat.Over.FinitePresentation

end CommAlgCat.Over.FinitePresentation

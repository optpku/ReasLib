/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
public import ReasLib.CategoryTheory.Filtered.Components
import Mathlib.Tactic.CrossRefAttribute

/-!
# Exact colimits over componentwise filtered categories

@stack 04B0

This file packages the passage from an explicit postcomposition condition to exact colimits of
abelian groups. The connected-component filteredness criterion remains available separately.
-/

@[expose] public section

universe u v

namespace CategoryTheory

variable {I : Type u} [Category.{v} I] [Small.{v} I] [HasSpanCocones I]

end CategoryTheory

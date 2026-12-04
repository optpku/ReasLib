/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Abelian.Essential

/-!
# Essential subobjects and filtered colimits of modules

This module re-exports the definitions of essential subobjects and essential epimorphisms
alongside the exactness of filtered colimits in `ModuleCat`. An essential subobject meets
every nonzero subobject of the same ambient object nontrivially.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.Subobject.IsEssential

end CategoryTheory.Subobject.IsEssential

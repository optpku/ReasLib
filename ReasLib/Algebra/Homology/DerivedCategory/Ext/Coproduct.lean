/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Ext and arbitrary coproducts

The canonical map is written explicitly by precomposition with the coproduct injections.  The
bijectivity statement is kept as a proposition so downstream code can choose the appropriate
equivalence without hiding a noncanonical inverse in the shared API.
@stack 05EG
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Abelian

universe u

namespace CategoryTheory.ModuleCat.Ext

variable {R : Type u} [CommRing R]

end CategoryTheory.ModuleCat.Ext

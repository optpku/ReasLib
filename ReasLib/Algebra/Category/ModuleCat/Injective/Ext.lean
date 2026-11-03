/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Category.ModuleCat.Injective
public import Mathlib.Algebra.Module.Injective
public import Mathlib.Data.List.TFAE
public import ReasLib.CategoryTheory.Abelian.Injective.Ext
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Injective modules from ideal-quotient extension groups

This is the module-category specialization of the categorical degree-one Ext criterion.  The
ideal-quotient test family is kept here, alongside Baer's criterion, rather than in the generic
abelian-category API.
@stack 0AVF
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Abelian

universe u

namespace CategoryTheory.ModuleCat

variable {R : Type u} [Ring R]

end CategoryTheory.ModuleCat

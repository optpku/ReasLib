/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import ReasLib.CategoryTheory.Abelian.Injective.Ext

/-!
# Lemma 15.55.3

@stack 0AVE
-/

@[expose] public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Abelian.Ext

universe u

/- Lemma 15.55.3 (0AVE): an `R`-module is injective if and only if every degree-one extension
into it vanishes. -/
#check @injective_iff_subsingleton_ext_one

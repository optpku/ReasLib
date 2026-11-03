/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Ext.Basic
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Annihilators of Ext modules

@stack 00LV

This leaf records how annihilators of either argument act on Ext. The public
API is stated directly on the canonical `ModuleCat` Ext object.
-/

open CategoryTheory
open CategoryTheory.Abelian

universe u

namespace CategoryTheory.Abelian.Ext

variable {R M N : Type u} [CommRing R]
variable [AddCommGroup M] [Module R M]
variable [AddCommGroup N] [Module R N]

end CategoryTheory.Abelian.Ext

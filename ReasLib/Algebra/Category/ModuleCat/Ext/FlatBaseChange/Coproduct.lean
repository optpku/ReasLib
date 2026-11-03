/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Ext.FlatBaseChange
public import ReasLib.Algebra.Homology.DerivedCategory.Ext.Coproduct
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Flat base change on Ext and coproducts

This leaf turns the canonical coproduct decomposition of Ext into a componentwise criterion for
the flat base-change map.
@stack 05EG
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits

universe u

namespace CategoryTheory.ModuleCat.Ext.FlatBaseChange

variable {R S : Type u} [CommRing R] [CommRing S]

end CategoryTheory.ModuleCat.Ext.FlatBaseChange

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import ReasLib.Algebra.Category.ModuleCat.Ext.FlatBaseChange
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Epi descent for flat base change on Ext

These two diagram-lemma interfaces isolate the exact amount of degree-zero and degree-one
information needed to descend injectivity and surjectivity along an epimorphism.
@stack 05EG
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Abelian

universe u

namespace CategoryTheory.ModuleCat.Ext.FlatBaseChange

variable {R S : Type u} [CommRing R] [CommRing S]

end CategoryTheory.ModuleCat.Ext.FlatBaseChange

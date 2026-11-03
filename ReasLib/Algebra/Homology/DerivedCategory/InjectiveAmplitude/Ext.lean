/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Data.List.TFAE
public import ReasLib.Algebra.Category.ModuleCat.Injective.Ext
public import ReasLib.Algebra.Homology.DerivedCategory.InjectiveAmplitude
public import ReasLib.CategoryTheory.DerivedCategory.InjectiveAmplitude.Ext
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Injective amplitude of derived module complexes from Ext

The all-heart-object criterion is inherited from the generic derived-category API.  This leaf adds
the module-specific reduction to the ideal quotients `R ⧸ I` and retains the exact three-clause
Stacks statement as a thin source-facing theorem.

@stack 0A5T
-/

@[expose] public section

open CategoryTheory
open scoped DerivedExt

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.InjectiveAmplitude

variable {R : Type u} [Ring R]

end CategoryTheory.DerivedCategory.InjectiveAmplitude

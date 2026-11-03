/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Ext
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Ordinary Ext and the derived single-object functor

Mathlib's `CategoryTheory.Abelian.Ext` owns ordinary Ext and its additive equivalence with
shifted morphisms between degree-zero single objects.  This leaf adds the two composition
formulas needed by downstream derived-category calculations without aliasing that canonical API.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Preadditive
open scoped DerivedExt

universe w' w v u

noncomputable section

namespace CategoryTheory.Abelian.Ext

variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasExt.{w} C] [HasDerivedCategory.{w'} C]

end CategoryTheory.Abelian.Ext

end

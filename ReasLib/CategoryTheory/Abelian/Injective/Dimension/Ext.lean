/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Abelian.Injective.Dimension
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Injective Dimension from Ext Vanishing

A uniform Ext-vanishing hypothesis gives a strict bound for every object
by Mathlib’s fixed-target criterion.
-/

open CategoryTheory.Abelian
open CategoryTheory.Abelian.Ext

universe w v u

namespace CategoryTheory.HasInjectiveDimensionLT

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  [EnoughProjectives C]

/-- Lemma 13.27.8 (Stacks `0EWW`): uniform vanishing of degree-`p` Ext groups
gives injective dimension strictly less than `p` for every target object.

As in the fixed-target form, enough projectives are required for dimension shifting. -/
@[stacks 0EWW]
theorem of_uniform_ext
    (p : ℕ) (hExt : ∀ A B : C, Subsingleton (Ext B A p)) (A : C) :
    HasInjectiveDimensionLT A p :=
  hasInjectiveDimensionLT_of_enoughProjectives A p (fun B ↦ hExt A B)

end CategoryTheory.HasInjectiveDimensionLT

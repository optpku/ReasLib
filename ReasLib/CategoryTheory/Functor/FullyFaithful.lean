/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Fully Faithful Functors from Bijective Hom Maps

This leaf packages a family of bijective maps on Hom sets as Mathlib's concrete
`Functor.FullyFaithful` structure.  It is independent of additive, linear, shifted, or
triangulated structure.
-/

@[expose] public section

noncomputable section

universe vC uC vD uD

namespace CategoryTheory.Functor.FullyFaithful

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]

end CategoryTheory.Functor.FullyFaithful

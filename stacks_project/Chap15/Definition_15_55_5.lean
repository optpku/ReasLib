/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.CharacterModule.Functor
public import ReasLib.Algebra.Category.ModuleCat.Free.Adjunction
public import ReasLib.CategoryTheory.NatTrans.Arrow
import StacksCheckRecall

/-!
# Definition 15.55.5

@stack 01D9

For an arbitrary ring `R`, character duality sends left `R`-modules contravariantly to left
`Rᵐᵒᵖ`-modules.  The free-forget counit packages the functorial free presentation
`F(M) ⟶ M`; its arrow functor records these maps as objects of `Arrow (ModuleCat R)`.
-/

@[expose] public section

open CategoryTheory

universe u v

/- Definition 15.55.5 (1): character duality over a ring is the canonical contravariant functor
to modules over the opposite ring. -/

/- Definition 15.55.5 (2): the counit of the free-forget adjunction is the functorial
surjection from the free module on the underlying set to the original module. -/

/- For a commutative ring, the opposite-ring action identifies with the usual character-module
endofunctor. -/


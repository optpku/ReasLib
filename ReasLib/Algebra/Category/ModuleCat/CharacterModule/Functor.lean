/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Preadditive.Opposite
public import ReasLib.Algebra.Module.CharacterModule
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# The character-module functor

For a commutative ring, character duality is a contravariant endofunctor on
modules. For an arbitrary ring, the natural target consists of modules over
the opposite ring.
-/

open CategoryTheory

universe u v

namespace CharacterModule

section Commutative

variable (R : Type u) [CommRing R]

/-- A character module, bundled as an `R`-module. -/
@[stacks 01D9 "commutative character-module object"]
abbrev moduleObj (M : ModuleCat.{v} R) : ModuleCat.{v} R :=
  ModuleCat.of R (CharacterModule M)

/-- Precomposition as a morphism between bundled character modules. -/
@[stacks 01D9 "commutative character-module dual map"]
def dualMap {M N : ModuleCat.{v} R} (f : M ⟶ N) :
    moduleObj R N ⟶ moduleObj R M :=
  ModuleCat.ofHom (CharacterModule.dual f.hom)

/- Proof strategy: unfold `dualMap` and use
`CharacterModule.dual_apply`. -/

/- Proof strategy: extensionality on a character and a module element, then
use `dualMap_apply`. -/

/- Proof strategy: extensionality and `dualMap_apply`. -/

/- Proof strategy: extensionality and additivity of each character. -/

/- Proof strategy: unfold `functor`; the two maps are definitionally equal. -/

/- Proof strategy: unfold `functor`, rewrite opposite addition, and apply
`dualMap_add`. -/

end Commutative

section Opposite

variable (R : Type u) [Ring R]

/-- A character module, bundled over the opposite ring. -/
@[stacks 01D9 "opposite-ring character-module object"]
abbrev oppositeObj (M : ModuleCat.{v} R) : ModuleCat.{v} Rᵐᵒᵖ :=
  ModuleCat.of Rᵐᵒᵖ (CharacterModule M)

/- Proof strategy: unfold `dualOppositeMap` and apply
`CharacterModule.dualOpposite_apply`. -/

/- Proof strategy: apply `ModuleCat.hom_ext` and
`CharacterModule.dualOpposite_id`. -/

/- Proof strategy: apply `ModuleCat.hom_ext` and
`CharacterModule.dualOpposite_comp`. -/

/- Proof strategy: extensionality and pointwise additivity of characters. -/

/- Proof strategy: unfold `opFunctor`; the two maps are definitionally
equal. -/

/- Proof strategy: unfold `opFunctor`, rewrite opposite addition, and apply
`dualOppositeMap_add`. -/

end Opposite

end CharacterModule

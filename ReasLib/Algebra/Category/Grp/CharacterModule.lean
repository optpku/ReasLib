/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Module.CharacterModule
public import Mathlib.CategoryTheory.Preadditive.Opposite

/-!
# Character duality on additive commutative groups

This file bundles precomposition of additive characters as a contravariant functor on
additive commutative groups.
-/

@[expose] public section

open CategoryTheory

universe u

namespace CharacterModule

/-- Precomposition of characters, bundled as a morphism of additive commutative groups. -/
def dualAddMap {M N : AddCommGrpCat.{u}} (f : M ⟶ N) :
    AddCommGrpCat.of (CharacterModule N) ⟶ AddCommGrpCat.of (CharacterModule M) :=
  AddCommGrpCat.ofHom (CharacterModule.dual f.hom.toIntLinearMap).toAddMonoidHom

end CharacterModule

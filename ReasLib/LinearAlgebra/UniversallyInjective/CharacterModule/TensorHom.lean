/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.CharacterModule.TensorHom.Splitting
public import ReasLib.LinearAlgebra.UniversallyInjective.CharacterModule

/-!
# Universal injectivity and character-module tensor–Hom

This module re-exports the character-module tensor–Hom and splitting interface
alongside universal injectivity for module maps. Universal injectivity means that
a map remains injective after tensoring with any module.
-/

@[expose] public section

open CategoryTheory

universe u

namespace CharacterModule.TensorHom

end CharacterModule.TensorHom

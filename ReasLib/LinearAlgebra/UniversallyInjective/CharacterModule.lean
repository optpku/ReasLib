/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.CharacterModule.TensorHom
public import ReasLib.LinearAlgebra.UniversallyInjective

/-!
# Universal injectivity and character modules

This module re-exports universal injectivity of linear maps, meaning injectivity after
tensoring with every module. It also re-exports character-module tensor–Hom duality, which
identifies the character module of a tensor product with linear maps from the first
factor into the character module of the second.
-/

@[expose] public section

open CategoryTheory

universe u

namespace CharacterModule

end CharacterModule

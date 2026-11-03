/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.CategoryTheory.Limits.Shapes.SplitCoequalizer
public import ReasLib.Algebra.Category.ModuleCat.CharacterModule.TensorHom

@[expose] public section

/-!
# Split coequalizers of right-tensored character modules

Tensor–Hom duality transports morphisms and split coequalizers of character
modules after tensoring their underlying modules on the right.
-/

open CategoryTheory
open scoped MonoidalCategory

universe u

namespace CharacterModule.TensorHom

variable (R : Type u) [CommRing R]

end CharacterModule.TensorHom

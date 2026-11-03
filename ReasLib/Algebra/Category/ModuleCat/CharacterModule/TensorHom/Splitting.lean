/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.EpiMono
public import ReasLib.Algebra.Category.ModuleCat.CharacterModule.TensorHom

@[expose] public section

open CategoryTheory
open scoped MonoidalCategory

universe u

namespace CharacterModule.TensorHom

variable (R : Type u) [CommRing R]

end CharacterModule.TensorHom

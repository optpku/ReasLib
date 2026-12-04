/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.EpiMono
public import ReasLib.Algebra.Category.ModuleCat.CharacterModule.TensorHom

/-!
# Tensor–Hom duality and split morphisms

This module brings together categorical results on monomorphisms, epimorphisms,
and split morphisms with tensor–Hom duality for character modules. Over a
commutative ring, the character module of a tensor product is linearly
equivalent to the module of linear maps from the first factor to the character
module of the second.
-/

@[expose] public section

open CategoryTheory
open scoped MonoidalCategory

universe u

namespace CharacterModule.TensorHom

variable (R : Type u) [CommRing R]

end CharacterModule.TensorHom

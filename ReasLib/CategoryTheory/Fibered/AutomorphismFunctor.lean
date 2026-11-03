/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Pushforward
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Basic

/-!
# Automorphism functors of cofibered-in-groupoids objects

A supplied cleavage of the opposite projection defines a covariant automorphism
functor on the under-category of the image of a total-category object.
-/

@[expose] public section

open CategoryTheory Opposite Under

universe u₁ v₁ u₂ v₂

variable {C : Type u₁} [Category.{v₁} C]
variable {F : Type u₂} [Category.{v₂} F]

namespace CategoryTheory.Functor.Cleavage

open Fiber

variable {p : F ⥤ C}

end CategoryTheory.Functor.Cleavage

namespace CategoryTheory.Functor

open Fiber Chosen

end CategoryTheory.Functor

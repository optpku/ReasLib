/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper

open CategoryTheory CategoryTheory.Limits

@[expose] public section

universe w v u uA vA

namespace CategoryTheory.GrothendieckTopology.Point

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}
variable (Φ : J.Point.{w})
variable {A : Type uA} [Category.{vA} A]

end CategoryTheory.GrothendieckTopology.Point

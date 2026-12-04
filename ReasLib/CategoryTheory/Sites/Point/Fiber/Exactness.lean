/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper

/-!
# Exact functors and skyscraper sheaves at a point

This module re-exports the categories of bundled left exact, right exact, and exact functors,
defined by preservation of finite limits, finite colimits, or both, respectively. It also
re-exports the skyscraper sheaf functor at a point of a site and its adjunction with the sheaf
fiber functor, in which the skyscraper sheaf functor is the right adjoint.
-/

open CategoryTheory CategoryTheory.Limits

@[expose] public section

universe w v u uA vA

namespace CategoryTheory.GrothendieckTopology.Point

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}
variable (Φ : J.Point.{w})
variable {A : Type uA} [Category.{vA} A]

end CategoryTheory.GrothendieckTopology.Point

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Continuous
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.Closed
public import Mathlib.CategoryTheory.Sites.Sheaf

/-!
# Comparison of Grothendieck topologies

The order relation between two topologies on one category induces continuous and cocontinuous
identity functors in opposite directions.
-/

@[expose] public section

universe u v

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C]

end CategoryTheory.Functor

namespace CategoryTheory.GrothendieckTopology

variable {C : Type u} [Category.{v} C] {J J' : GrothendieckTopology C}

end CategoryTheory.GrothendieckTopology

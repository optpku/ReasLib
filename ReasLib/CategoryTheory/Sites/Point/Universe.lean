/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Point.Basic
public import Mathlib.CategoryTheory.Types.Basic

/-!
# Points of sites and the category of types

This module re-exports Mathlib's theory of points of Grothendieck sites,
including the fiber functors on presheaves and sheaves. It also re-exports
the category of types, whose morphisms are functions.
-/

@[expose] public section

open CategoryTheory.Limits

universe u v w

namespace CategoryTheory.GrothendieckTopology.Point

end CategoryTheory.GrothendieckTopology.Point

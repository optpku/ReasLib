/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Canonical

/-!
# Representable sheaves and the canonical topology

This module re-exports the canonical Grothendieck topology, the finest topology
on a category for which every representable presheaf is a sheaf. A topology is
subcanonical exactly when it lies below the canonical topology. On a subcanonical
site, the Yoneda embedding factors through the category of sheaves as a fully
faithful functor.
-/

@[expose] public section

universe u v

namespace CategoryTheory.Sheaf

end CategoryTheory.Sheaf

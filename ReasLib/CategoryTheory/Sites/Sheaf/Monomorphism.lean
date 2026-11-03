/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.ConcreteSheafification
public import ReasLib.CategoryTheory.Presheaf.MonoEpi

/-!
# Monomorphisms of sheaves

This module records the sectionwise injectivity criterion for morphisms of
Type-valued sheaves.
-/

@[expose] public section

open CategoryTheory Opposite

universe u v w

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

end CategoryTheory.Sheaf

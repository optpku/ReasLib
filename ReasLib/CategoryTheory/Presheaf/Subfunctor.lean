/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Subfunctor.Image
public import ReasLib.CategoryTheory.Presheaf.Basic

/-!
# Subpresheaves and image factorization

The range subfunctor supplies the canonical epi-mono factorization of a
morphism of type-valued presheaves.
-/

@[expose] public section

universe u v w

namespace CategoryTheory.Subfunctor

variable {C : Type u} [Category.{v} C]

end CategoryTheory.Subfunctor

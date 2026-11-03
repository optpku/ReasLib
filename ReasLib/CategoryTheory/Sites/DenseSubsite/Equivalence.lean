/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv
public import Mathlib.CategoryTheory.Sites.CoverLifting

/-!
# Dense-subsite equivalences on sheaves

The dense-subsite comparison theorem in mathlib supplies the core equivalence. This module owns
the cocontinuous-pushforward formulation used by applications with chosen pointwise right Kan
extensions.
-/

@[expose] public section

universe u₁ u₂ v₁ v₂ w

namespace CategoryTheory.Functor.IsDenseSubsite

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

end CategoryTheory.Functor.IsDenseSubsite

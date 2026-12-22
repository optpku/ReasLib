/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Basic.Core

/-!
# Chosen-cleavage reindexing congruence and coherence

This leaf owns comparisons for equal base arrows, specified composites, and
the objectwise pentagon and base-congruence laws for selected reindexing.
-/

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

open _root_.CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C]
variable {S : Type u₂} [Category.{v₂} S]

namespace Functor

-- Use the underlying universal properties here, rather than the unproved computation
-- lemmas in the general cleavage API.
private theorem coherence_ext {p : S ⥤ C} {U V : C} {f : V ⟶ U}
    {x y : p.Fiber V} {z : S} {cart : y.1 ⟶ z}
    (hcart : p.IsStronglyCartesian f cart) (φ ψ : x ⟶ y)
    (h : φ.1 ≫ cart = ψ.1 ≫ cart) : φ = ψ := by
  apply Fiber.hom_ext
  exact @IsStronglyCartesian.ext C S _ _ p V U y.1 z f cart hcart V x.1
    (𝟙 V) φ.1 ψ.1 φ.2 ψ.2 h

end Functor

end CategoryTheory

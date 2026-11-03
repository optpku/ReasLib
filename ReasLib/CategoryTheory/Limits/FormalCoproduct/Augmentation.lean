/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Limits.FormalCoproduct.Over
public import ReasLib.CategoryTheory.Limits.FormalCoproduct.Presheaf

/-!
# Augmentations of fixed-target formal coproducts

This module gives the canonical map from the representable presheaf of a formal coproduct of
arrows into `X` to the representable presheaf of `X`.
-/

@[expose] public section

universe w v u

namespace CategoryTheory

open Opposite

namespace Limits
namespace FormalCoproduct

variable {C : Type u} [Category.{v} C]

end FormalCoproduct
end Limits
end CategoryTheory

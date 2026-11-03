/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CoGrothendieck.Map2

/-!
# Pointwise computations for co-Grothendieck action

Formulas for the vertical `2`-cell induced by a modification, first at the general based
co-Grothendieck layer and then at the pointwise-groupoidal bundled layer.
-/

@[expose] public section

universe w v₁ v₂ u

namespace CategoryTheory.Pseudofunctor.CoGrothendieck

open Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

variable {𝒞 : Type u} [Category.{v₁} 𝒞]

end CategoryTheory.Pseudofunctor.CoGrothendieck

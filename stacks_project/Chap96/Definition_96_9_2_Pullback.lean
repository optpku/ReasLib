/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.PresheafPullback

/-!
# Presheaf pullback and small étale restriction

The pullback API is owned by the groupoid-fibration library. The small étale
restriction name below preserves the interface used by the sheaf constructions.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor
open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u a b

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}} {X : GroupoidsOver S}

variable {A : Type a} [Category.{b} A]

end AlgebraicGeometry.GroupoidsOver

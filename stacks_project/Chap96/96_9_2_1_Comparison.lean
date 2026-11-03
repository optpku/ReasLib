/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.Comparison

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u a b

variable {S : Scheme.{u}} {X : GroupoidsOver S}

namespace AlgebraicGeometry.GroupoidsOver

end AlgebraicGeometry.GroupoidsOver

variable {A : Type a} [Category.{b} A] {x y : X.total} (φ : x ⟶ y)
variable (F : X.totalᵒᵖ ⥤ A) (V' : (X.p.obj y).left.Etale)


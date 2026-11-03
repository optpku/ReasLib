/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Pullback

/-!
# The module base-change morphism of a commutative square

The comparison is the adjoint of the pulled-back counit. Its construction requires only
commutativity of the square; invertibility is a separate property.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

variable {S : Scheme.{u}} {X X' Y Y' : AlgebraicSpace S}
variable {f : X ⟶ Y} {g : X' ⟶ Y'} {i : X' ⟶ X} {j : Y' ⟶ Y}

end AlgebraicGeometry.AlgebraicSpace.Modules

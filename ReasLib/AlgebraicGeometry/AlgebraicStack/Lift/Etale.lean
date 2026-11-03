/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Lift.Category

/-!
# Étaleness of compatible morphisms of lifts
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicStack
open Bicategory
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack.Lift
namespace Object
namespace Hom

variable {S : Scheme.{u}} {X X' : GroupoidsOver S}

variable {iX : X ⟶ X'} 
variable {W : AlgebraicSpace S} 

end Hom
end Object
end AlgebraicGeometry.AlgebraicStack.Lift

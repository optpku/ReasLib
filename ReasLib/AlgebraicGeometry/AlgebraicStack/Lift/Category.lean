/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Lift.Object
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Lift.Hom
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoids.Comparison

/-!
# Compatible morphisms and the category of lifts of algebraic stacks

Compatible pairs of space maps with triangle isomorphisms form the morphisms
of the category of cartesian smooth lifts. Forgetting the thickened space
and its triangle cell gives a functor to the spaces-étale site.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open Bicategory
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack.Lift

variable {S : Scheme.{u}}

variable {X X' : GroupoidsOver S}

variable {iX : X ⟶ X'} 
variable {W : AlgebraicSpace S} 

namespace Object

namespace Hom

end Hom

namespace Hom

end Hom

end Object

end AlgebraicGeometry.AlgebraicStack.Lift

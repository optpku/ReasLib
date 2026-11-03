/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Lift.Gerbe
public import ReasLib.AlgebraicGeometry.AlgebraicStack.FirstOrderThickening
public import ReasLib.CategoryTheory.Fibered.Gerbe.Band
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.GerbeDescent
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent

/-!
# Abelian automorphisms and quasi-coherent bands of first-order lifts
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicStack
open Functor.IsFibered.InGroupoids
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack.Lift

variable {S : Scheme.{u}} {X X' : GroupoidsOver S}

variable (iX : X ⟶ X') 
variable {W : AlgebraicSpace S} 

end AlgebraicGeometry.AlgebraicStack.Lift

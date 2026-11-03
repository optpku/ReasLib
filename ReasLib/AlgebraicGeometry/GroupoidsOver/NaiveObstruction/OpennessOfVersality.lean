/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.NaiveObstruction.VersalAt

/-! # Openness of versality from a naive obstruction morphism -/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor
open Algebra
open DerivedCategory
open scoped NaiveCotangent
open TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}} [IsLocallyNoetherian S]
variable {X : GroupoidsOver S} 
variable {ξ : ObjectOverAffineOpen X} [LocallyOfFiniteType ξ.toS]
variable {E : Minus (ModuleCat.{u} ξ.carrier)}
variable (obstructionMap :
    Minus.ι.obj E ⟶ Algebra.naiveCotangentObject ξ.base ξ.carrier)
variable (u0 : Spec (CommRingCat.of ξ.carrier))
variable [IsFiniteTypePoint u0]

end AlgebraicGeometry.GroupoidsOver

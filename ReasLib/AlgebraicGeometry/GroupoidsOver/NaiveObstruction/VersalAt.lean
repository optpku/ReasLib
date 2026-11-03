/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.VersalAt
public import ReasLib.AlgebraicGeometry.GroupoidsOver.ObjectOverAffineOpen
public import ReasLib.AlgebraicGeometry.GroupoidsOver.CanonicalElement
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Ext.Functor
public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex.SquareZeroComparison
public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex.Augmentation
public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex.Homology

/-! # Versality criteria from individual naive obstruction morphisms -/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor
open Algebra
open DerivedCategory
open scoped NaiveCotangent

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

section ResidueHomology

variable (k : Type u) [Field k] [Algebra ξ.carrier k]

end ResidueHomology

end AlgebraicGeometry.GroupoidsOver

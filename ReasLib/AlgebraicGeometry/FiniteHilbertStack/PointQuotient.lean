/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Cartesian
public import ReasLib.CategoryTheory.Fibered.Stack.Stackification
public import ReasLib.AlgebraicGeometry.FiniteHilbertStack.Base
public import ReasLib.AlgebraicGeometry.FreeDimensionalAlgebra.Quotient

/-!
# The Spec comparison `[X/G] ⟶ H_d`

The functor sending a `T`-point of the universal free-algebra scheme to the
pullback of the universal finite free projection, lifted along stackification
to a 1-morphism of stacks in groupoids `[X/G] ⟶ H_d`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite Limits CartesianMonoidalCategory
open AlgebraicGeometry.FiniteHilbertStack
open AlgebraicGeometry.GroupoidAlgebraicSpace
open AlgebraicGeometry.GLFixOne
open Functor.IsFibered.InGroupoids.Stackification
open Finset
open scoped AlgebraicGeometry Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.FiniteHilbertStack

/-- The pullback of the universal family along a classifying map `T ⟶ baseScheme d`. -/
def specLeft {d : ℕ} [NeZero d] {U : Over specZ} (f : U.left ⟶ baseScheme d) :
    Scheme.{u} :=
  pullback (projection d) f

/-- The finite locally free scheme over `U` classified by a map to `baseScheme d`. -/
def specOver {d : ℕ} [NeZero d] {U : Over specZ} (f : U.left ⟶ baseScheme d) :
    Over specZ :=
  Over.mk (pullback.snd (projection d) f ≫ U.hom)

end AlgebraicGeometry.FiniteHilbertStack

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.CommAlgCat.Over.FinitePresentation

@[expose] public section

open CategoryTheory CommRingCat RingHom

universe u

/-- The property that a commutative algebra over `A` is finitely presented. -/
def IsFinitelyPresentedAlgebra {A : CommRingCat.{u}} (B : Under A) : Prop :=
  FinitePresentation (Hom.hom B.hom)

/-- The category of finitely presented commutative algebras over `A`. -/
abbrev FinitelyPresentedAlgebra (A : CommRingCat.{u}) :=
  ObjectProperty.FullSubcategory (fun B : Under A ↦ IsFinitelyPresentedAlgebra B)


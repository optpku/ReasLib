/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.CommAlgCat.Over.FinitePresentation

/-!
# Finitely presented commutative algebras over a ring

A commutative algebra over `A` is represented by an object of `Under A`, and it is
finitely presented when its structure map is a finitely presented ring homomorphism.
`FinitelyPresentedAlgebra A` is the full subcategory on these objects.
-/

@[expose] public section

open CategoryTheory CommRingCat RingHom

universe u

/-- The property that a commutative algebra over `A` is finitely presented. -/
def IsFinitelyPresentedAlgebra {A : CommRingCat.{u}} (B : Under A) : Prop :=
  FinitePresentation (Hom.hom B.hom)

/-- The category of finitely presented commutative algebras over `A`. -/
abbrev FinitelyPresentedAlgebra (A : CommRingCat.{u}) :=
  ObjectProperty.FullSubcategory (fun B : Under A ↦ IsFinitelyPresentedAlgebra B)


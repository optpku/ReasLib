/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.RingTheory.Extension.Cotangent.Basic
public import ReasLib.CategoryTheory.Linear.Functor
public import ReasLib.RingTheory.AlgHom.Lifting
public import ReasLib.RingTheory.RingHom.SquareZero.Solution

/-! # Polynomial presentation obstruction modules

The cotangent Hom cokernel, evaluation obstruction classes, and changes of coefficients.
-/

@[expose] public section

set_option backward.privateInPublic true
open CategoryTheory Algebra Algebra.Generators Algebra.Extension MvPolynomial
noncomputable section
universe u
namespace Algebra.NaiveCotangent.Obstruction

/-- Homomorphisms from `J/J²` into an `A`-module, linear over the presented ring along `φ`. -/
abbrev relationHom {Λ ι A : Type u} [CommRing Λ] [CommRing A] [Algebra Λ A]
    (J : Ideal (MvPolynomial ι Λ)) (φ : (MvPolynomial ι Λ ⧸ J) →ₐ[Λ] A)
    (N : Type u) [AddCommGroup N] [Module A N] : Type u :=
  (Generators.naive (I := J)).toExtension.Cotangent →ₛₗ[φ.toRingHom] N

/-- Homomorphisms from the free module on the presentation generators into an `A`-module. -/
abbrev generatorHom {Λ ι A : Type u} [CommRing Λ] [CommRing A] [Algebra Λ A]
    (J : Ideal (MvPolynomial ι Λ)) (φ : (MvPolynomial ι Λ ⧸ J) →ₐ[Λ] A)
    (N : Type u) [AddCommGroup N] [Module A N] : Type u :=
  ((ι →₀ MvPolynomial ι Λ ⧸ J) →ₛₗ[φ.toRingHom] N)

/-- Coordinatewise lifts of the images of the presentation generators. -/
private def coordinateLift {Λ ι A' A : Type u} [CommRing Λ] [CommRing A'] [CommRing A]
    [Algebra Λ A'] [Algebra Λ A]
    (π : A' →ₐ[Λ] A) [hπ : π.toRingHom.IsSquareZeroExtension]
    (J : Ideal (MvPolynomial ι Λ)) (φ : (MvPolynomial ι Λ ⧸ J) →ₐ[Λ] A) :
    ι → A' :=
  fun i ↦ Function.surjInv hπ.surjective (φ ((Generators.naive (I := J)).val i))

/-- `coordinateLift` lifts the images of the presentation generators. -/
private theorem coordinateLift_spec {Λ ι A' A : Type u} [CommRing Λ] [CommRing A'] [CommRing A]
    [Algebra Λ A'] [Algebra Λ A]
    (π : A' →ₐ[Λ] A) [π.toRingHom.IsSquareZeroExtension]
    (J : Ideal (MvPolynomial ι Λ)) (φ : (MvPolynomial ι Λ ⧸ J) →ₐ[Λ] A) (i : ι) :
    π (coordinateLift π J φ i) = φ ((Generators.naive (I := J)).val i) :=
  Function.surjInv_eq _ _

end Algebra.NaiveCotangent.Obstruction

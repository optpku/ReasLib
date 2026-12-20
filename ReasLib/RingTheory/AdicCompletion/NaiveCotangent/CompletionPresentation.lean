/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Noetherian.Defs
public import ReasLib.RingTheory.AdicCompletion.TopologicallyFiniteType
public import ReasLib.RingTheory.AdicCompletion.Noetherian
public import ReasLib.RingTheory.AdicCompletion.Polynomial.Evaluation
public import ReasLib.RingTheory.AdicCompletion.NaiveCotangent

/-!
# Completed presentations induced by finite-type polynomial presentations

Given a surjective presentation `α : A[x_ι] → B` of a finite-type algebra over a
Noetherian ring, completed evaluation induces a polynomial presentation of
the `I`-adic completion `B^∧`.
-/

@[expose] public section

noncomputable section

universe u

open Algebra.NaiveCotangent.Adic

namespace Algebra.NaiveCotangent.Adic

variable {A : Type u} [CommRing A] [IsNoetherianRing A]
variable {B : Type u} [CommRing B] [Algebra A B] [Algebra.FiniteType A B]
variable {ι : Type u}

/-- The `I`-adic completion `B^∧` of a finite-type `A`-algebra, taken along the
extended ideal `I B`. -/
abbrev algebraCompletion (I : Ideal A) (B : Type u) [CommRing B] [Algebra A B] : Type u :=
  AdicCompletion (I.map (algebraMap A B)) B

/-- Unfolding of `algebraCompletion I B` as the adic completion of `B` along `I B`. -/
theorem algebraCompletion_eq (I : Ideal A) (B : Type u) [CommRing B] [Algebra A B] :
    algebraCompletion I B = AdicCompletion (I.map (algebraMap A B)) B :=
  rfl

/-- The algebra map `A → B^∧` factors through `B`. -/
instance instAlgebraCompletion_isScalarTower (I : Ideal A) :
    IsScalarTower A B (algebraCompletion I B) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

/-- The dense map `A[x_ι] → A[x_ι]^∧` is an `A`-algebra homomorphism. -/
instance instPolynomialCompletion_isScalarTower (I : Ideal A) :
    IsScalarTower A (MvPolynomial ι A) (polynomialCompletion A I ι) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

/-- The ordinary polynomial presentation of `B` over `A` associated with a
chosen surjection `α : A[x_ι] → B`. -/
abbrev polynomialExtension (α : MvPolynomial ι A →ₐ[A] B) (hα : Function.Surjective α) :
    Algebra.Extension A B :=
  (Algebra.Generators.ofAlgHom α hα).toExtension

/-- The dense `A`-algebra map `A[x_ι] → A[x_ι]^∧`. -/
def polynomialToCompletionAlgHom (I : Ideal A) :
    MvPolynomial ι A →ₐ[A] polynomialCompletion A I ι :=
  IsScalarTower.toAlgHom A (MvPolynomial ι A) (polynomialCompletion A I ι)

variable (I : Ideal A)

end Algebra.NaiveCotangent.Adic

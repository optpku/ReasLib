/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Deformation.PresentedAlgebra

/-!
# Example 98.22.4 (Key example)

The naive-cotangent obstruction theory for a finite polynomial quotient over a
Noetherian ring, with its presentation, module comparisons, evaluation formula,
lifting criterion, naturality, and derived-composition description.
-/

@[expose] public section
open CategoryTheory AlgebraicGeometry Algebra Algebra.Generators Algebra.Extension
open MvPolynomial
open scoped NaiveCotangent
noncomputable section
universe u

variable {Λ ι : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Finite ι]
variable (J : Ideal (MvPolynomial ι Λ))

/- Example 98.22.4 (Key example): the affine slice carries the cotangent
obstruction theory. -/

#check (Algebra.Generators.naive_val _ (Function.surjInv_eq Ideal.Quotient.mk_surjective) :
  ∀ i : ι, (Generators.naive (I := J)).val i = Ideal.Quotient.mk J (MvPolynomial.X i))

#check (Algebra.Generators.ker_naive _ _ : (Generators.naive (I := J)).ker = J)

#check (Algebra.Generators.cotangentSpaceBasis (Generators.naive (I := J)) :
  Module.Basis ι (MvPolynomial ι Λ ⧸ J)
    (Generators.naive (I := J)).toExtension.CotangentSpace)

variable {A' A : Type u} [CommRing A'] [CommRing A]
variable [Algebra Λ A'] [Algebra Λ A]
variable (π : A' →ₐ[Λ] A) [π.toRingHom.IsSquareZeroExtension]
variable (φ : (MvPolynomial ι Λ ⧸ J) →ₐ[Λ] A)

namespace Algebra.NaiveCotangent.Obstruction

variable {B' B : Type u} [CommRing B'] [CommRing B]
variable [Algebra Λ B'] [Algebra Λ B]
variable (ρ : B' →ₐ[Λ] B) [ρ.toRingHom.IsSquareZeroExtension]
variable (ψ : (MvPolynomial ι Λ ⧸ J) →ₐ[Λ] B)
variable (τ : A' →ₐ[Λ] B') (σ : A →ₐ[Λ] B)
variable (hcomm : ρ.comp τ = σ.comp π) (hφψ : ψ = σ.comp φ)

end Algebra.NaiveCotangent.Obstruction

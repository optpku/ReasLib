/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.RingTheory.Noetherian.Basic
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Additive
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Adjunction
public import ReasLib.Algebra.Homology.HomologicalComplex.Flat
public import ReasLib.Algebra.Homology.HomologicalComplex.KFlat
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import ReasLib.Algebra.Homology.CochainComplex.KFlat
public import ReasLib.Algebra.Category.ModuleCat.TensorProduct
public import ReasLib.Algebra.Homology.HomologicalComplex.Termwise.FiniteProjective
public import ReasLib.CategoryTheory.Iso.Explicit
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import ReasLib.CategoryTheory.Functor.FullyFaithful.Source
import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.FullyFaithful
public import ReasLib.Algebra.Homology.Embedding.Functor
public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex.BaseChange
public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex.Derived
public import ReasLib.RingTheory.AdicCompletion.NaiveCotangent.Derived
public import ReasLib.RingTheory.AdicCompletion.NaiveCotangent.CompletionPresentation

/-!
# Comparison of completed naive cotangent complexes with tensor base change

The component comparisons identify the completed Jacobian complex of the completed presentation
of `B^∧` with the two-term tensor model of `NL(α)`, and compare the resulting
object of `D(B^∧)` with derived extension of scalars of `NL_{B/A}`.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory
open CategoryTheory.Limits
open Algebra.Extension
open Algebra.Extension.NaiveCotangent
open Algebra.NaiveCotangent.Adic
open scoped TensorProduct

namespace Algebra.NaiveCotangent.Adic

variable {A : Type u} [CommRing A] [IsNoetherianRing A]
variable {B : Type u} [CommRing B] [Algebra A B] [Algebra.FiniteType A B]
variable {ι : Type u} [Fintype ι]

variable (α : MvPolynomial ι A →ₐ[A] B) (hα : Function.Surjective α) in
/-- The inclusion of `J = ker(α)` into `A[x_ι]`. -/
private def polynomialKerSubtype :
    (polynomialExtension α hα).ker →ₗ[(polynomialExtension α hα).Ring] (polynomialExtension α hα).Ring :=
  (polynomialExtension α hα).ker.subtype

variable (I : Ideal A)
variable (α : MvPolynomial ι A →ₐ[A] B) (hα : Function.Surjective α)

/-- The canonical finite-free identification of the cotangent space of `α`
with the free module on the variables. -/
private def cotangentSpaceFunEquiv :
    (polynomialExtension α hα).CotangentSpace ≃ₗ[B] (ι → B) :=
  (Algebra.Generators.ofAlgHom α hα).cotangentSpaceBasis.equivFun

/-- Degree-zero identification `B^∧ ⊗_B Ω(α) ≃ (ι → B^∧)`. -/
@[no_expose] def freeCotangentSpaceEquiv :
    algebraCompletion I B ⊗[B] (polynomialExtension α hα).CotangentSpace ≃ₗ[algebraCompletion I B]
      (ι → algebraCompletion I B) :=
  open Classical in
    (TensorProduct.AlgebraTensorModule.congr
        (LinearEquiv.refl (algebraCompletion I B) (algebraCompletion I B))
        (cotangentSpaceFunEquiv α hα)).trans
      (TensorProduct.piScalarRight B (algebraCompletion I B) (algebraCompletion I B) ι)

/-- Completion-as-tensor for the conormal module of `α`:
`B^∧ ⊗_B (J / J²) ≃ (J / J²)^∧`. -/
def cotangentTensorCompletionEquiv :
    algebraCompletion I B ⊗[B] (polynomialExtension α hα).Cotangent ≃ₗ[algebraCompletion I B]
      AdicCompletion (I.map (algebraMap A B)) (polynomialExtension α hα).Cotangent :=
  @AdicCompletion.ofTensorProductEquivOfFiniteNoetherian B _ (I.map (algebraMap A B))
    (polynomialExtension α hα).Cotangent _ _
    (Algebra.FiniteType.isNoetherianRing A B)
    (Cotangent.finite
      ((isNoetherianRing_iff_ideal_fg (R := MvPolynomial ι A)).mp inferInstance
        (polynomialExtension α hα).ker))

/-- Higher components of the tensor model of `NL(α)` are the zero object of
`ModuleCat`. -/
private def tensorModelComponentSuccIsoUnit (n : ℕ) :
    (BaseChange.tensorModel (polynomialExtension α hα) :
        ChainComplex (ModuleCat (algebraCompletion I B)) ℕ).X (n + 2) ≅
      ModuleCat.of (algebraCompletion I B) PUnit :=
  ChainComplex.mk'XIso
    (ModuleCat.of (algebraCompletion I B)
      (algebraCompletion I B ⊗[B] (polynomialExtension α hα).CotangentSpace))
    (ModuleCat.of (algebraCompletion I B)
      (algebraCompletion I B ⊗[B] (polynomialExtension α hα).Cotangent))
    (ModuleCat.ofHom
      (LinearMap.baseChange (algebraCompletion I B)
        (polynomialExtension α hα).cotangentComplex))
    (fun {_ _} _ ↦
      ⟨ModuleCat.of (algebraCompletion I B) PUnit, 0, zero_comp⟩)
    n

end Algebra.NaiveCotangent.Adic

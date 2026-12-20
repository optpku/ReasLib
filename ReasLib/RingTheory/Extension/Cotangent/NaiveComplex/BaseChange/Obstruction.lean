/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.Single
public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import ReasLib.Algebra.Homology.Embedding.Functor
public import ReasLib.CategoryTheory.DerivedCategory.Ext
public import ReasLib.CategoryTheory.Shift.ShiftedHom.Adjunction
public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex.BaseChange
public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex.BaseChange.Derived
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Restriction.Single
public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex.ExtendScalars
public import ReasLib.RingTheory.RingHom.SquareZero.Fiber

/-!
# Connecting Ext classes for square-zero extensions

Let `A' → A` be a square-zero extension, let `B` be an `A)-algebra, and let
`N` be a `B)-module. The ordinary tensor product of the naive cotangent complex
of `A` over `A'` with `B` over `A` defines an object of the derived category
of `B)-modules.

Given a connecting morphism from the naive cotangent complex of `B` over `A` to
the shift by one of this tensor object, `RingHom.SquareZeroExtension.connectingExtTwo`
composes it with an `Ext¹` class of the tensor object with coefficients in `N`.
The composite is an `Ext²` class of the naive cotangent complex of `B` over `A`
with the same coefficients.
-/

universe u

@[expose] public section

noncomputable section

namespace RingHom.SquareZeroExtension

open CategoryTheory DerivedCategory HomologicalComplex ComplexShape
open CategoryTheory.Pretriangulated
open Algebra Algebra.Generators Algebra.Extension
open Algebra.Extension.NaiveCotangent
open Algebra.NaiveCotangent.DerivedBaseChange
open RingHom.SquareZeroExtension
open scoped DerivedExt NaiveCotangent DerivedTensorWithAlgebra

variable {A' A : Type u} [CommRing A'] [CommRing A]
variable (π : A' →+* A) [π.IsSquareZeroExtension]
variable (B : Type u) [CommRing B] [Algebra A B]
variable {N : Type u} [AddCommGroup N] [Module B N] [Module A N] [IsScalarTower A B N]

/-- The underived base change `NL{A⁄A'} ⊗[A] B`, as an object of `D(ModuleCat B)`. -/
def underivedTensorObject :
    -- Local instance justification (noncanonical choice): Algebra A' A is determined by the explicit square-zero π; a global instance cannot infer π among competing ring homs.
    letI := algebraOfSquareZero π
    DerivedCategory (ModuleCat B) :=
  -- Local instance justification (noncanonical choice): Algebra A' A is determined by the explicit square-zero π; a global instance cannot infer π among competing ring homs.
  letI := algebraOfSquareZero π
  Q.obj ((NaiveCotangent.BaseChange.tensorModel
      (Generators.self A' A).toExtension).extend embeddingDownNat)

/-- The connecting Ext² class of a class in Ext¹ of the underived tensor, given an
explicit connecting morphism `γ : NL{B⁄A} ⟶ (NL{A⁄A'} ⊗[A] B)⟦1⟧`. -/
def connectingExtTwo
    (γ :
      -- Local instance justification (noncanonical choice): Algebra A' A is determined by the explicit square-zero π; a global instance cannot infer π among competing ring homs.
      letI := algebraOfSquareZero π
      Algebra.naiveCotangentObject A B ⟶ (underivedTensorObject π B)⟦(1 : ℤ)⟧)
    (ξ :
      -- Local instance justification (noncanonical choice): Algebra A' A is determined by the explicit square-zero π; a global instance cannot infer π among competing ring homs.
      letI := algebraOfSquareZero π
      Ext⁽(1 : ℤ)⁾(underivedTensorObject π B,
        (singleFunctor (ModuleCat B) (0 : ℤ)).obj (ModuleCat.of B N))) :
    Ext⁽(2 : ℤ)⁾(Algebra.naiveCotangentObject A B,
      (singleFunctor (ModuleCat B) (0 : ℤ)).obj (ModuleCat.of B N)) :=
  ShiftedHom.comp γ ξ rfl

set_option backward.privateInPublic true in
/-- The identity-on-carriers comparison between `N` as an `A`-module and the
restriction of scalars of `N` along `A → B`. -/
private def restrictCoeffIso :
    ModuleCat.of A N ≅
      (ModuleCat.restrictScalars (algebraMap A B)).obj (ModuleCat.of B N) :=
  (@AddEquiv.toLinearEquiv A N
      ((ModuleCat.restrictScalars (algebraMap A B)).obj (ModuleCat.of B N))
      _ _ _
      inferInstance
      ((ModuleCat.restrictScalars (algebraMap A B)).obj (ModuleCat.of B N)).isModule
      (AddEquiv.refl N)
      (fun r x ↦ by
        change r • x = (algebraMap A B) r • x
        exact (IsScalarTower.algebraMap_smul B r x).symm)).toModuleIso

/-- The degree-one component of a Hom representative of Ext¹_A(NL{A⁄A'}, N). -/
private def extOne_cotangentHom_one
    (f :
      -- Local instance justification (noncanonical choice): Algebra A' A is determined by the explicit square-zero π; a global instance cannot infer π among competing ring homs.
      letI := algebraOfSquareZero π
      (Generators.self A' A).toExtension.Cotangent →ₗ[A] N) :
    -- Local instance justification (noncanonical choice): Algebra A' A is determined by the explicit square-zero π; a global instance cannot infer π among competing ring homs.
    letI := algebraOfSquareZero π
    (Algebra.naiveCotangent A' A).X 1 ⟶ ModuleCat.of A N :=
  -- Local instance justification (noncanonical choice): Algebra A' A is determined by the explicit square-zero π; a global instance cannot infer π among competing ring homs.
  letI := algebraOfSquareZero π
  let P := (Generators.self A' A).toExtension
  (componentOneIso P).hom ≫
    ModuleCat.ofHom
      (f ∘ₗ (liftEquiv P).toLinearMap)

end RingHom.SquareZeroExtension

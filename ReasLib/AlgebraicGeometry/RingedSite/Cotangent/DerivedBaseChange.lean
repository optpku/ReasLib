/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.CategoryTheory.IsomorphismClasses
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Additive
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Tensor
public import ReasLib.Algebra.Category.ModuleCat.Tor.Independence
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Adjunction
public import ReasLib.AlgebraicTopology.SimplicialObject.Evaluation
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalLeftDerived.Composition.ExactFirst
public import ReasLib.CategoryTheory.Limits.ChangeOfIndex
public import ReasLib.CategoryTheory.Sites.Presheaf.InverseImage
public import ReasLib.RingTheory.Algebra.TensorProduct.RightAlgebra
public import ReasLib.AlgebraicGeometry.RingedSite.Cotangent.PolynomialSite

/-!
# Derived-tensor comparison for a commutative square of rings

A commutative square of rings induces an underived `A'`-module map `B ⊗[A] A' ⟶ B'` and a
canonical morphism `B ⊗[A]^L A' ⟶ B'[0]` in `D(A')`. Invertibility of that morphism is the
derived-tensor base-change hypothesis, which makes the derived-colimit comparison
`Lπ_! ∘ g⁻¹ ⇒ Lπ'_!` an isomorphism on `D(Ab)`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open ComplexShape
open scoped CategoryTheory
open scoped TensorProduct
open Algebra.TensorProduct
open scoped Algebra.TensorProduct.Right

noncomputable section

universe u q q' t

namespace RingedSite.Cotangent.Functoriality

variable {A A' B B' : CommRingCat.{u}}
variable {α : A ⟶ B} {ρ : A ⟶ A'} {β : A' ⟶ B'} {φ : B ⟶ B'}

/-- The `A`-module `B` induced by a ring homomorphism `α : A ⟶ B`. -/
abbrev moduleCatOfHom (α : A ⟶ B) : ModuleCat.{u} A :=
  @ModuleCat.of (A : Type u) _ (B : Type u) _ (algebraOfHom α).toModule

/-- The tensor product `B ⊗[A] A'` determined by the left and top arrows of a ring square. -/
abbrev tensorCarrier (α : A ⟶ B) (ρ : A ⟶ A') : Type u :=
  @TensorProduct (A : Type u) _ (B : Type u) (A' : Type u) _ _
    (algebraOfHom α).toModule (algebraOfHom ρ).toModule

/-- The `A'`-module structure on `B ⊗[A] A'` via the right tensor factor. -/
abbrev tensorCarrierModule (α : A ⟶ B) (ρ : A ⟶ A') :
    Module (A' : Type u) (tensorCarrier α ρ) :=
  @Algebra.toModule (A' : Type u) (tensorCarrier α ρ) _ _
    (@rightAlgebra (A : Type u) (B : Type u) (A' : Type u) _ _
      (algebraOfHom α) _ (algebraOfHom ρ))

/-- The `A'`-module `B ⊗[A] A'` induced by a pair of ring maps out of `A`. -/
abbrev tensorModuleCat (α : A ⟶ B) (ρ : A ⟶ A') : ModuleCat.{u} A' :=
  @ModuleCat.of (A' : Type u) _ (tensorCarrier α ρ) _ (tensorCarrierModule α ρ)

/-- The comparison from categorical scalar extension of `B` along `ρ` to `B ⊗[A] A'`. -/
noncomputable def extendScalarsToTensor (α : A ⟶ B) (ρ : A ⟶ A') :
    (ModuleCat.extendScalars ρ.hom).obj (moduleCatOfHom α) ⟶ tensorModuleCat α ρ :=
  (@ModuleCat.ExtendScalars.tensorIso (A : Type u) (A' : Type u) _ _ (algebraOfHom ρ)
      (moduleCatOfHom α)).hom ≫
    @ModuleCat.ofHom (A' : Type u) _ (@TensorProduct (A : Type u) _ (A' : Type u) (B : Type u) _ _
      (algebraOfHom ρ).toModule (algebraOfHom α).toModule) (tensorCarrier α ρ) _ _ _
      (tensorCarrierModule α ρ)
      (@commRight (A : Type u) (A' : Type u) (B : Type u) _ _ (algebraOfHom ρ) _
        (algebraOfHom α)).toLinearMap

variable [HasColimitsOfShape (polynomialSite α)ᵒᵖ AddCommGrpCat.{u}]
variable [HasColimitsOfShape (polynomialSite β)ᵒᵖ AddCommGrpCat.{u}]
variable [HasDerivedCategory.{t} AddCommGrpCat.{u}]
variable [HasDerivedCategory.{q} ((polynomialSite α)ᵒᵖ ⥤ AddCommGrpCat.{u})]
variable [HasDerivedCategory.{q'} ((polynomialSite β)ᵒᵖ ⥤ AddCommGrpCat.{u})]

end RingedSite.Cotangent.Functoriality


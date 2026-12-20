/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.CategoryTheory.EssentialImage
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor
public import ReasLib.CategoryTheory.InverseSystem.Sequential
public import ReasLib.CategoryTheory.Sites.ConstantSheaf.IdealPower
public import ReasLib.AlgebraicGeometry.Scheme.ProEtale.Derived.Basic

/-!
# Ideal-power derived reductions and their degree-zero sections

The inverse system `n ↦ K ⊗ᴸ underline(Λ / I ^ n)` has canonical quotient
transitions. Constancy of derived module sheaves is essential-image membership
for the derived constant-sheaf functor. Degree-zero homology and sections
give the corresponding inverse system of modules.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open Opposite
open scoped CategoryTheory.DerivedCategory.DerivedTensor

noncomputable section

universe u w

namespace AlgebraicGeometry.Scheme.ProEt

variable {Λ : Type w} [CommRing Λ]
variable {X : Scheme.{u}}
variable [HasWeakSheafify (topology X) (ModuleCat.{w} Λ)]
variable [Abelian (Sheaf (topology X) (ModuleCat.{w} Λ))]
variable [HasDerivedCategory (Sheaf (topology X) (ModuleCat.{w} Λ))]
variable [MonoidalCategory (Sheaf (topology X) (ModuleCat.{w} Λ))]

-- Local declaration justification (instance diamond): module sheaves inherit
-- `HasZeroMorphisms` and `Preadditive` through `FullSubcategory`, whereas derived
-- tensor and exact derived functors use `Abelian.toPreadditive`. Suppress the
-- two embedding instances only while elaborating the affected declarations.
-- Parameter blocks restore both instances before any public declaration; each
-- declaration below uses its own scoped suppression.
attribute [-instance] ObjectProperty.instHasZeroMorphismsFullSubcategory Preadditive.fullSubcategory
variable [MonoidalPreadditive (Sheaf (topology X) (ModuleCat.{w} Λ))]
variable [∀ (K L : CochainComplex (Sheaf (topology X) (ModuleCat.{w} Λ)) ℤ),
  HomologicalComplex.HasMapBifunctor K L
    (curriedTensor (Sheaf (topology X) (ModuleCat.{w} Λ))) (ComplexShape.up ℤ)]

attribute [instance] ObjectProperty.instHasZeroMorphismsFullSubcategory Preadditive.fullSubcategory

attribute [-instance] ObjectProperty.instHasZeroMorphismsFullSubcategory Preadditive.fullSubcategory in
/-- The degree-zero complex of the constant sheaf of `Λ / I ^ n`. -/
def idealPowerSingle (I : Ideal Λ) (n : ℕ) :
    DerivedCategory (Sheaf (topology X) (ModuleCat.{w} Λ)) :=
  (DerivedCategory.singleFunctor (Sheaf (topology X) (ModuleCat.{w} Λ)) (0 : ℤ)).obj
    ((constantIdealPowerQuotientSheafSystem (topology X) I).obj (op n))

attribute [-instance] ObjectProperty.instHasZeroMorphismsFullSubcategory Preadditive.fullSubcategory in
/-- The successor map of constant ideal-power sheaves, induced by `Ideal.Quotient.factor`. -/
def idealPowerQuotientSheafStep (I : Ideal Λ) (n : ℕ) :
    (constantIdealPowerQuotientSheafSystem (topology X) I).obj (op (n + 1)) ⟶
      (constantIdealPowerQuotientSheafSystem (topology X) I).obj (op n) :=
  (constantIdealPowerQuotientSheafSystem (topology X) I).map (homOfLE (Nat.le_succ n)).op

attribute [-instance] ObjectProperty.instHasZeroMorphismsFullSubcategory Preadditive.fullSubcategory in
/-- The derived successor on degree-zero constant ideal-power complexes. -/
def idealPowerSingleStep (I : Ideal Λ) (n : ℕ) :
    (idealPowerSingle I (n + 1) :
      DerivedCategory (Sheaf (topology X) (ModuleCat.{w} Λ))) ⟶
      (idealPowerSingle I n :
        DerivedCategory (Sheaf (topology X) (ModuleCat.{w} Λ))) :=
  (DerivedCategory.singleFunctor (Sheaf (topology X) (ModuleCat.{w} Λ)) (0 : ℤ)).map
    (idealPowerQuotientSheafStep I n)

attribute [-instance] ObjectProperty.instHasZeroMorphismsFullSubcategory Preadditive.fullSubcategory
variable [(constantSheaf (topology X) (ModuleCat.{w} Λ)).Additive]
variable [PreservesFiniteLimits (constantSheaf (topology X) (ModuleCat.{w} Λ))]
variable [PreservesFiniteColimits (constantSheaf (topology X) (ModuleCat.{w} Λ))]

attribute [instance] ObjectProperty.instHasZeroMorphismsFullSubcategory Preadditive.fullSubcategory

attribute [-instance] ObjectProperty.instHasZeroMorphismsFullSubcategory Preadditive.fullSubcategory in
/-- A derived sheaf of `Λ`-modules is a complex of constant sheaves when it lies in the
essential image of `constantSheaf.mapDerivedCategory`. -/
def IsConstantComplex
    (L : DerivedCategory (Sheaf (topology X) (ModuleCat.{w} Λ))) : Prop :=
  (constantSheaf (topology X) (ModuleCat.{w} Λ)).mapDerivedCategory.essImage L

end AlgebraicGeometry.Scheme.ProEt

end

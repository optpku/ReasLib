/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.Monoidal
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Tensor.HomologicalComplex
import Mathlib.Tactic.CrossRefAttribute

/-!
# Change-of-rings projection formula for cochain complexes

@stack 064M

For a ring map `f : R →+* S`, restriction of scalars identifies
`L ⊗[S] (S ⊗[R] K)` with `L|_R ⊗[R] K`.  This file keeps the construction at four reusable
layers: modules, arbitrary homological complexes, cochain bicomplexes, and unbounded totalized
tensor products.

The comparison maps are explicit tensor-product cancellation maps and coproduct comparisons.
In particular, the final isomorphism does not choose an inverse from a separately asserted
`IsIso` proposition.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory ComplexShape
open scoped TensorProduct

universe u v

namespace ModuleCat.RestrictScalars

variable {R S : Type u} [CommRing R] [CommRing S]

/-- The module-level projection formula for a fixed `S`-module.  The local scalar-action pins
identify the action induced by `f` with the action expected by the canonical tensor-cancellation
map; exporting either pin would create a competing global module structure. -/
@[stacks 064M "module change-of-rings projection formula"]
noncomputable def tensorExtendComponentIso
    (f : R →+* S) (M : ModuleCat.{u} S) (X : ModuleCat.{u} R) :
    ((ModuleCat.extendScalars f) ⋙ (curriedTensor (ModuleCat S)).obj M ⋙
      (ModuleCat.restrictScalars.{u} f)).obj X ≅
      ((curriedTensor (ModuleCat R)).obj
        ((ModuleCat.restrictScalars f).obj M)).obj X :=
  letI : Algebra R S := f.toAlgebra
  letI : Module R M := Module.compHom M f
  letI : IsScalarTower R S M :=
    IsScalarTower.restrictScalars R S M
  (ModuleCat.restrictScalars f).mapIso
    ((TensorProduct.AlgebraTensorModule.cancelBaseChange R S S M X).toModuleIso)

/-- The restricted tensor bicomplex underlying `L ⊗[S] (S ⊗[R] K)`. -/
abbrev tensorExtendBicomplexSource
    (f : R →+* S) (L : CochainComplex (ModuleCat.{u} S) ℤ)
    (K : CochainComplex (ModuleCat.{u} R) ℤ) :
    HomologicalComplex₂ (ModuleCat.{u} R) (up ℤ) (up ℤ) :=
  (((ModuleCat.restrictScalars.{u} f).mapHomologicalComplex (up ℤ)).mapHomologicalComplex
    (up ℤ)).obj
      ((((curriedTensor (ModuleCat S)).mapBifunctorHomologicalComplex (up ℤ) (up ℤ)).obj
        L).obj (((ModuleCat.extendScalars f).mapHomologicalComplex (up ℤ)).obj K))

/-- The tensor bicomplex underlying `L|_R ⊗[R] K`. -/
abbrev tensorExtendBicomplexTarget
    (f : R →+* S) (L : CochainComplex (ModuleCat.{u} S) ℤ)
    (K : CochainComplex (ModuleCat.{u} R) ℤ) :
    HomologicalComplex₂ (ModuleCat.{u} R) (up ℤ) (up ℤ) :=
  ((((curriedTensor (ModuleCat R)).mapBifunctorHomologicalComplex (up ℤ) (up ℤ)).obj
    (((ModuleCat.restrictScalars.{u} f).mapHomologicalComplex (up ℤ)).obj L)).obj K)

/-- Restriction of scalars applied after totalizing a cochain bicomplex. -/
abbrev mapTotalSource
    (f : R →+* S)
    (B : HomologicalComplex₂ (ModuleCat.{u} S) (up ℤ) (up ℤ)) :
    CochainComplex (ModuleCat.{u} R) ℤ :=
  ((ModuleCat.restrictScalars.{u} f).mapHomologicalComplex (up ℤ)).obj
    (HomologicalComplex₂.total B (up ℤ))

/-- Totalization after restricting every term of a cochain bicomplex. -/
abbrev mapTotalTarget
    (f : R →+* S)
    (B : HomologicalComplex₂ (ModuleCat.{u} S) (up ℤ) (up ℤ)) :
    CochainComplex (ModuleCat.{u} R) ℤ :=
  HomologicalComplex₂.total
    ((((ModuleCat.restrictScalars.{u} f).mapHomologicalComplex (up ℤ)).mapHomologicalComplex
      (up ℤ)).obj B) (up ℤ)

/-- The degreewise coproduct comparison between `mapTotalTarget` and `mapTotalSource`. -/
noncomputable def mapTotalComponentIso
    (f : R →+* S)
    (B : HomologicalComplex₂ (ModuleCat.{u} S) (up ℤ) (up ℤ)) (n : ℤ) :
    (mapTotalTarget f B).X n ≅ (mapTotalSource f B).X n :=
  (PreservesCoproduct.iso (ModuleCat.restrictScalars.{u} f)
    (B.toGradedObject.mapObjFun (ComplexShape.π (up ℤ) (up ℤ) (up ℤ)) n)).symm

end ModuleCat.RestrictScalars

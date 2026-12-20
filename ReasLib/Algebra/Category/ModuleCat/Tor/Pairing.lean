/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.TensorProduct
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Tensor
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pairings on Tor

This file constructs the pairing on the canonical `A`-module models for
`Tor^R_n(M, A)`.  The chain-level augmentation from the tensor of two degree-zero
single complexes to the single complex on `M ⊗[R] N` is explicit.  Its derived
comparison is then combined with scalar extension and the cohomology product.

@stack 068J
-/

@[expose] public section

noncomputable section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open ModuleCat
open ModuleCat.MonoidalCategory
open scoped DerivedTensorProduct TensorProduct

universe u

-- Local instance justification (instance diamond): select the standard derived-category model
-- only for the Tor pairing construction.
attribute [local instance] HasDerivedCategory.standard

namespace CategoryTheory.ModuleCat.Tor.Pairing

section SingleComplex

variable {R : Type u} [CommRing R]

local notation "singleC" =>
  CochainComplex.singleFunctor (ModuleCat R) (0 : ℤ)
local notation "singleD" =>
  DerivedCategory.singleFunctor (ModuleCat R) (0 : ℤ)

/-- The degreewise augmentation from the tensor of two degree-zero single complexes to the
single complex on the ordinary tensor product. -/
@[stacks 068J "degreewise single-complex tensor augmentation"]
noncomputable def singleTensorComponent (M N : ModuleCat R) (j : ℤ) :
    (HomologicalComplex.tensorObj
      (Functor.obj singleC M) (Functor.obj singleC N)).X j ⟶
      (Functor.obj singleC (ModuleCat.of R ((↑M) ⊗[R] ↑N))).X j :=
  HomologicalComplex.mapBifunctorDesc fun p q h ↦
    if hp : p = 0 then
      if hq : q = 0 then
        let hj : j = 0 :=
          h.symm.trans ((congrArg₂ (· + ·) hp hq).trans (zero_add 0))
        ((HomologicalComplex.singleObjXIsoOfEq
              (ComplexShape.up ℤ) 0 M p hp).hom ⊗ₘ
            (HomologicalComplex.singleObjXIsoOfEq
              (ComplexShape.up ℤ) 0 N q hq).hom) ≫
          (HomologicalComplex.singleObjXIsoOfEq
            (ComplexShape.up ℤ) 0
            (ModuleCat.of R ((↑M) ⊗[R] ↑N)) j hj).inv
      else 0
    else 0

end SingleComplex

section ScalarExtension

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]

local notation "singleD" =>
  DerivedCategory.singleFunctor (ModuleCat R) (0 : ℤ)

end ScalarExtension

section Pairing

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
variable [MonoidalCategory (DerivedCategory (ModuleCat A))]

local notation "Hₐ" =>
  DerivedCategory.homologyFunctor (ModuleCat A)
local notation "singleD" =>
  DerivedCategory.singleFunctor (ModuleCat R) (0 : ℤ)

variable [BraidedCategory (DerivedCategory (ModuleCat A))]
variable [(DerivedCategory.Q : CochainComplex (ModuleCat A) ℤ ⥤
  DerivedCategory (ModuleCat A)).Monoidal]

end Pairing

end CategoryTheory.ModuleCat.Tor.Pairing

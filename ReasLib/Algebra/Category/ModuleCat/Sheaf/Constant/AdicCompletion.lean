/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import ReasLib.Algebra.Category.ModuleCat.IdealPower.Functor
public import ReasLib.CategoryTheory.Sites.ConstantSheaf.IdealPower

/-!
# Completed constant sheaves of modules

The sheaf `lim n, (M / I ^ n M)̲` attached to a module `M`, together with the
restriction-of-scalars form used for finite modules over the adic completion.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Ideal.PowerQuotient
open Opposite

noncomputable section

universe u v w

namespace CategoryTheory.ConstantSheaf.AdicCompletion

variable {C : Type u} [Category.{v} C] {R : Type w} [CommRing R]

/-- The inverse system `n ↦ M / I ^ n M` in `ModuleCat R`. -/
def moduleSystem (I : Ideal R) (M : ModuleCat.{w} R) :
    ℕᵒᵖ ⥤ ModuleCat.{w} R :=
  Functor.ofOpSequence (stageStep I M)

variable (J : GrothendieckTopology C) [HasWeakSheafify J (ModuleCat.{w} R)]

/-- The inverse system of constant sheaves `n ↦ (M / I ^ n M)̲`. -/
def constantSystem (I : Ideal R) (M : ModuleCat.{w} R) :
    ℕᵒᵖ ⥤ Sheaf J (ModuleCat.{w} R) :=
  moduleSystem I M ⋙ constantSheaf J (ModuleCat.{w} R)

/-- The completed constant sheaf `lim n, (M / I ^ n M)` of an `R`-module. -/
def ofModule (I : Ideal R) (M : ModuleCat.{w} R) :
    Sheaf J (ModuleCat.{w} R) :=
  limit (constantSystem J I M)

/-- Projection of the completed constant sheaf onto the constant sheaf of a quotient stage. -/
def ofModule_π (I : Ideal R) (M : ModuleCat.{w} R) (n : ℕ) :
    ofModule J I M ⟶ (constantSheaf J (ModuleCat.{w} R)).obj (stage I M n) :=
  limit.π (constantSystem J I M) (op n)

/-- Stagewise identification of `R / I ^ n R` with the ring quotient `R / I ^ n`. -/
def stageIsoIdealQuotient (I : Ideal R) (n : ℕ) :
    stage I (ModuleCat.of R R) n ≅ idealPowerQuotientSequence I n :=
  LinearEquiv.toModuleIso
    (Submodule.quotEquivOfEq (I ^ n • (⊤ : Submodule R R)) (I ^ n) (by
      rw [Ideal.smul_eq_mul, Ideal.mul_top]))

/-- The completed constant sheaf of an `AdicCompletion I R`-module, regarded as
an `R`-module sheaf by restriction of scalars along `algebraMap R (AdicCompletion I R)`. -/
abbrev ofAdicModule (I : Ideal R) (M : ModuleCat.{w} (AdicCompletion I R)) :
    Sheaf J (ModuleCat.{w} R) :=
  ofModule J I ((ModuleCat.restrictScalars (algebraMap R (AdicCompletion I R))).obj M)

end CategoryTheory.ConstantSheaf.AdicCompletion

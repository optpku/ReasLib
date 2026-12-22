/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.ConstantSheaf.IdealPower
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Basic
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Inclusion
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.ToUnbounded
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Homology
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Homology.Plus
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Homology.Minus
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Homology.Bounded
public import ReasLib.CategoryTheory.Sites.LocallyConstant.Finite
public import ReasLib.CategoryTheory.Sites.LocallyConstant.Finite.RestrictScalars
import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.Tactic.CrossRefAttribute

/-!
# Ideal-power quotients and locally constant cohomology

This leaf records the successor-stage closure of finite-type locally constant cohomology under
derived tensoring with the constant ideal-power quotient sheaves.  The quotient stages are the
concrete owners from `ConstantSheaf.IdealPower`; no existential stage package is exposed.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open DerivedCategory.TStructure

noncomputable section

universe u v w

namespace CategoryTheory.Sheaf.LocallyConstant.FiniteType.Cohomology

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {Λ : Type w} [CommRing Λ]
variable [HasWeakSheafify J (ModuleCat.{w} Λ)]
variable [∀ U : C, HasWeakSheafify (J.over U) (ModuleCat.{w} Λ)]

/-- The object property of locally constant sheaves of finite `Λ / I ^ n`-modules, expressed
on their underlying `Λ`-module sheaves by restriction along the quotient map. -/
@[stacks 094I "finite-type locally constant quotient coefficients"]
abbrev finiteTypeLocallyConstantIdealPowerModule (J : GrothendieckTopology C)
    (I : Ideal Λ) (n : ℕ)
    [hJ : ∀ U : C, HasWeakSheafify (J.over U) (ModuleCat.{w} Λ)] :
    ObjectProperty (Sheaf J (ModuleCat.{w} Λ)) :=
  finiteTypeLocallyConstantRestrictedModule (R := Λ) J
    (Ideal.Quotient.mk (I ^ n)) (hJ := hJ)

variable [IsNoetherianRing Λ]
variable [((J.W : MorphismProperty (Cᵒᵖ ⥤ ModuleCat.{w} Λ))).IsMonoidal]
variable [Abelian (Sheaf J (ModuleCat.{w} Λ))]
variable [CategoryWithHomology (Sheaf J (ModuleCat.{w} Λ))]
variable [HasDerivedCategory (Sheaf J (ModuleCat.{w} Λ))]
variable [MonoidalCategory (DerivedCategory (Sheaf J (ModuleCat.{w} Λ)))]

end CategoryTheory.Sheaf.LocallyConstant.FiniteType.Cohomology

end

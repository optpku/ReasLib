/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorScalarExtension
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SameSiteTensorExtension.Monoidal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import Mathlib.CategoryTheory.Localization.Monoidal.Functor

/-!
# Tensor comparison for tensor-and-sheafification scalar extension

The sectionwise base-change maps descend through the existing module
sheafification. The lifting comparison uses the two actual adjunctions.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory

noncomputable section

universe c v w

namespace SheafOfModules.TensorScalarExtension.Commutative

variable {C : Type c} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable {R R' : Sheaf J CommRingCat.{w}} (α : R ⟶ R')

abbrev sourceRing := Sheaf.ringSheafOfComm R
abbrev targetRing := Sheaf.ringSheafOfComm R'

/-- The original ring map in the canonical underlying ring presentation. -/
abbrev scalarMap : sourceRing (R := R) ⟶ targetRing (R' := R') :=
  Sheaf.ringSheafOfCommMap α

/-- Commutativity in the underlying ring-sheaf presentation uses the original operations. -/
theorem source_mul_comm (U : Cᵒᵖ) (x y : (sourceRing (R := R)).obj.obj U) :
    x * y = y * x := by
  exact @mul_comm (R.obj.obj U) inferInstance x y

/-- The target underlying ring sheaf retains commutativity. -/
theorem target_mul_comm (U : Cᵒᵖ) (x y : (targetRing (R' := R')).obj.obj U) :
    x * y = y * x := by
  exact @mul_comm (R'.obj.obj U) inferInstance x y

variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

local instance sourcePresheafMonoidal :
    MonoidalCategory (PresheafOfModules.{w} (sourceRing (R := R)).obj) :=
  PresheafOfModulesOfCommRing.monoidalCategory (R := R.obj)

local instance targetPresheafMonoidal :
    MonoidalCategory (PresheafOfModules.{w} (targetRing (R' := R')).obj) :=
  PresheafOfModulesOfCommRing.monoidalCategory (R := R'.obj)

end SheafOfModules.TensorScalarExtension.Commutative

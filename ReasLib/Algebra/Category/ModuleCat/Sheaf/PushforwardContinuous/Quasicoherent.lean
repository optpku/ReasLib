/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous.LocallySurjective
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent.Quotient
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Quasicoherent structure-module quotients

A locally surjective coefficient map identifies the pushed-forward source unit as a quotient of
the target unit. Local generation of the kernel is precisely the additional input needed for
quasicoherence.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v u' v' w

namespace SheafOfModules.PushforwardContinuous

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable {F : C ⥤ D} [F.IsContinuous J K]
variable {S : Sheaf J RingCat.{w}} {R : Sheaf K RingCat.{w}}
variable [HasSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [∀ U : C, HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
variable [∀ U : C, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]

end SheafOfModules.PushforwardContinuous

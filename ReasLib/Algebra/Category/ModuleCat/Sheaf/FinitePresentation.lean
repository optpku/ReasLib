/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteType
public import ReasLib.CategoryTheory.Sites.Over.SheafCompose
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Finitely presented sheaves of modules

This file owns kernel and cokernel closure statements for Mathlib's
`SheafOfModules.IsFinitePresentation` predicate.  The results are formulated over an arbitrary
sheaf of rings on a site, independently of ringed-space specializations.
-/

@[expose] public section

open CategoryTheory Limits

noncomputable section

universe u v w

namespace SheafOfModules.IsFinitePresentation

section IsoTransport

variable {C : Type w} [Category.{v} C] {J : GrothendieckTopology C}
variable {R : Sheaf J RingCat.{u}}
variable [HasWeakSheafify J AddCommGrpCat.{u}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [∀ X : C, HasWeakSheafify (J.over X) AddCommGrpCat.{u}]
variable [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]

end IsoTransport

variable {C : Type w} [Category.{v} C] {J : GrothendieckTopology C}
variable {R : Sheaf J RingCat.{u}}
variable [HasWeakSheafify J AddCommGrpCat.{u}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [J.HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})]
variable [∀ X : C, HasWeakSheafify (J.over X) AddCommGrpCat.{u}]
variable [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]

end SheafOfModules.IsFinitePresentation

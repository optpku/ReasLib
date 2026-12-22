/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Differentials
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
import Mathlib.Tactic.CrossRefAttribute

/-!
# Localization of relative differentials

Restriction to the slice site over an object preserves the sheaf of relative
differentials.  The API is stated at the generic ringed-site level and uses
the canonical `over` constructions for sheaves and module sheaves.
-/

@[expose] public section

open CategoryTheory
open SheafOfModules.RingedSite

noncomputable section

universe u v

namespace SheafOfModules.RingedSite.RelativeDifferentials

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable [∀ U : C, HasWeakSheafify (J.over U) AddCommGrpCat.{max u v}]
variable [∀ U : C,
  (J.over U).WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable {O₁ O₂ : Sheaf J CommRingCat.{max u v}}

/-- The restriction of a commutative-ring sheaf morphism to the slice site
over `U`. -/
abbrev localizedMap (phi : O₁ ⟶ O₂) (U : C) :
    O₁.over U ⟶ O₂.over U :=
  (J.overPullback CommRingCat.{max u v} U).map phi

/-- The relative-differentials sheaf of the localized ring morphism. -/
abbrev localized (phi : O₁ ⟶ O₂) (U : C) :
    SheafOfModules (CategoryTheory.Sheaf.ringSheafOfComm (J := J.over U) (O₂.over U)) :=
  relativeDifferentials (localizedMap phi U)

end SheafOfModules.RingedSite.RelativeDifferentials

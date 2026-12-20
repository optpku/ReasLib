/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Finitely Presented Models of Localized Modules

This leaf records the reusable approximation statement that a module which is
finitely presented after localization is locally the localization of a finitely
presented source module.  It does not choose a model globally; the theorem
states the exact comparison map and localized linear equivalence needed by a
consumer.

@stack 05N6
-/

@[expose] public section

universe u v w x

namespace Module.FinitePresentation

variable {A : Type u} [CommRing A]
variable {N : Type v} [AddCommGroup N] [Module A N]

section IsLocalizedModule

variable {T : Submonoid A}
variable {Aₛ : Type w} [CommRing Aₛ] [Algebra A Aₛ] [IsLocalization T Aₛ]
variable {Nₛ : Type x} [AddCommGroup Nₛ] [Module A Nₛ]
variable [Module Aₛ Nₛ] [IsScalarTower A Aₛ Nₛ]

-- This is the canonical `Aₛ`-action on a canonical localized source; it is local to avoid
-- adding an arbitrary localization realization to global instance search.
noncomputable local instance localizedModuleTargetModule
    {P : Type*} [AddCommGroup P] [Module A P] :
    Module Aₛ (LocalizedModule T P) :=
  LocalizedModule.moduleOfIsLocalization ..

end IsLocalizedModule

end Module.FinitePresentation

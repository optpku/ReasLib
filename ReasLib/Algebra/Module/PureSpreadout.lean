/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.Flat.Basic
public import ReasLib.Algebra.Module.ContentIdeal
public import ReasLib.LinearAlgebra.QuotientByIdeal
public import ReasLib.LinearAlgebra.UniversallyInjective

/-!
# Ingredients for spreading out pure module maps

This module re-exports finite presentation, localization, projectivity, and flatness
for working with modules over a ring and its localizations. It also provides access
to content ideals, maps induced on quotients by ideal multiples, and universal
injectivity of linear maps, meaning injectivity after tensoring with any module.
-/

@[expose] public section

universe u v w x y z

namespace Module.PureSpreadout

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
variable (S : Submonoid B) {N : Type w} [AddCommGroup N]
variable [Module (Localization S) N] [Module B N] [Module A N]
variable [IsScalarTower B (Localization S) N] [IsScalarTower A B N]
variable [Module.FinitePresentation (Localization S) N]
variable {N' : Type x} [AddCommGroup N'] [Module B N'] [Module A N']
variable [IsScalarTower A B N'] [Module.FinitePresentation B N']
variable [Module.Projective A N']

end Module.PureSpreadout

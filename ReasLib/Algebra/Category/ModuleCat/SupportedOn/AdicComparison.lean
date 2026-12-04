/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.IdealPower.Quotient.Sequential
public import ReasLib.Algebra.Category.ModuleCat.SupportedOn.Sequential

/-!
# Adic quotients and sequential systems of modules

This module collects the inverse systems of adic quotients `M / I ^ n M` and
`I ^ m M / I ^ (m + n) M` for fixed `m`. It also makes available the maps
obtained by localizing the transition morphisms of a sequential inverse system
at a prime.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.SupportedOn

variable {A : Type u} [CommRing A]

end CategoryTheory.ModuleCat.SupportedOn

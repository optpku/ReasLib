/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Bimod.EilenbergWatts.Linear
public import ReasLib.CategoryTheory.Monoidal.Bimod.Module

/-!
# Admissible functors and flatness

This module re-exports the category of `R`-linear, right-exact functors between right-module
categories that preserve small coproducts. It also re-exports balanced tensoring for left and
right modules over monoid objects in a monoidal category, where flatness means that the
associated tensor functor is exact.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Bimod
open Module.Bimodule.RelativeTensor

universe u

namespace ModuleCat
namespace EilenbergWatts

variable {R A B K : Type u}
variable [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
variable [AddCommGroup K] [Module R K] [Module A K] [Module Bᵐᵒᵖ K]
variable [IsScalarTower R A K] [IsScalarTower R Bᵐᵒᵖ K]
variable [SMulCommClass A Bᵐᵒᵖ K]

end EilenbergWatts
end ModuleCat

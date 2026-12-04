/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Bimod.EilenbergWatts.Linear
public import Mathlib.RingTheory.Finiteness.Defs

/-!
# Eilenberg–Watts functors and finiteness

This module re-exports the full subcategory of functors between right-module
categories that are linear over the ground ring, right exact, and preserve direct
sums. It also re-exports Mathlib's finiteness predicates, including `Module.Finite`
for finite generation as a module.
-/

@[expose] public section

open CategoryTheory
open Module.Bimodule.RelativeTensor

universe u

namespace ModuleCat
namespace EilenbergWatts

variable {R A B K : Type u}
variable [CommRing R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
variable [AddCommGroup K] [Module R K] [Module A K] [Module Bᵐᵒᵖ K]
variable [IsScalarTower R A K] [IsScalarTower R Bᵐᵒᵖ K]
variable [SMulCommClass A Bᵐᵒᵖ K]

end EilenbergWatts
end ModuleCat

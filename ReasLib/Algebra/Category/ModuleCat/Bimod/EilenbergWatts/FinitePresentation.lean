/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Bimod.EilenbergWatts.Linear
public import ReasLib.Algebra.Category.ModuleCat.FinitePresentation

/-!
# Admissible functors and finitely presented modules

This module re-exports linear, right-exact functors between right-module categories that
preserve small coproducts, together with the finite-presentation API for bundled modules.
The latter identifies algebraic finite presentation with categorical finite presentability
and expresses every module as a filtered colimit of finitely presented modules.
-/

@[expose] public section

open CategoryTheory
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

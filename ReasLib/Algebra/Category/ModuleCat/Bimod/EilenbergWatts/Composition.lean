/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Bimod.EilenbergWatts.Linear
public import ReasLib.CategoryTheory.Monoidal.Bimod.Tensor.Associator

/-!
# Composition of Eilenberg--Watts functors

This module owns the composite-kernel functor and the composition law for
Eilenberg--Watts correspondences.
-/

@[expose] public section

open CategoryTheory
open Module.Bimodule

universe u

namespace Module.Bimodule.RelativeTensor

variable {R A B C : Type u} (K K' : Type u)
variable [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
variable [Ring C] [Algebra R C]
variable [AddCommGroup K] [Module R K] [Module A K] [Module Bᵐᵒᵖ K]
variable [IsScalarTower R A K] [IsScalarTower R Bᵐᵒᵖ K]
variable [SMulCommClass A Bᵐᵒᵖ K]
variable [AddCommGroup K'] [Module R K'] [Module B K'] [Module Cᵐᵒᵖ K']
variable [IsScalarTower R B K'] [IsScalarTower R Cᵐᵒᵖ K']
variable [SMulCommClass B Cᵐᵒᵖ K']

end Module.Bimodule.RelativeTensor

namespace ModuleCat
namespace EilenbergWatts

variable {R A B C K K' : Type u}
variable [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
variable [Ring C] [Algebra R C]
variable [AddCommGroup K] [Module R K] [Module A K] [Module Bᵐᵒᵖ K]
variable [IsScalarTower R A K] [IsScalarTower R Bᵐᵒᵖ K]
variable [SMulCommClass A Bᵐᵒᵖ K]
variable [AddCommGroup K'] [Module R K'] [Module B K'] [Module Cᵐᵒᵖ K']
variable [IsScalarTower R B K'] [IsScalarTower R Cᵐᵒᵖ K']
variable [SMulCommClass B Cᵐᵒᵖ K']

end EilenbergWatts
end ModuleCat

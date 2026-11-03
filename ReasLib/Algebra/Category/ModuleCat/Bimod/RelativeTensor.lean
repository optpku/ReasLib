/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import ReasLib.Algebra.Category.ModuleCat.Bimod
public import ReasLib.Algebra.Module.Bimodule.RelativeTensor.Map

/-!
# Concrete relative tensors as categorical bimodule tensors

This file compares the explicit quotient presentation of an ordinary relative tensor product
with Mathlib's coequalizer presentation of the tensor product of bimodule objects in
`ModuleCat`.  It is deliberately restricted to one universe, as is the monoidal structure on
`ModuleCat`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory RelativeTensor TensorProduct

noncomputable section

universe u

namespace Module.Bimodule.RelativeTensor

variable {R A B M N : Type u}
variable [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
variable [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M]
variable [IsScalarTower R Aᵐᵒᵖ M]
variable [AddCommGroup N] [Module R N] [Module A N] [Module Bᵐᵒᵖ N]
variable [IsScalarTower R A N] [IsScalarTower R Bᵐᵒᵖ N]
variable [SMulCommClass A Bᵐᵒᵖ N]

namespace FromTensorBimod

end FromTensorBimod

namespace ToTensorBimod

end ToTensorBimod

section Naturality

variable {M' N' : Type u}
variable [AddCommGroup M'] [Module R M'] [Module Aᵐᵒᵖ M']
variable [IsScalarTower R Aᵐᵒᵖ M']
variable [AddCommGroup N'] [Module R N'] [Module A N'] [Module Bᵐᵒᵖ N']
variable [IsScalarTower R A N'] [IsScalarTower R Bᵐᵒᵖ N']
variable [SMulCommClass A Bᵐᵒᵖ N']

end Naturality

end Module.Bimodule.RelativeTensor

end

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.LinearAlgebra.TensorProduct.Pi.FinitePresentation
public import ReasLib.RingTheory.Flatness.MittagLeffler.TensorProduct

/-!
# Finite Mittag-Leffler modules

For a finite module, the Mittag-Leffler condition supplies exactly the injectivity half missing
from the tensor-product characterization of finite presentation.
-/

@[expose] public section

universe u v

namespace Module.Finite

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

end Module.Finite

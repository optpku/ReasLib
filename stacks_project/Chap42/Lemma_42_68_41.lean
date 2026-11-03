/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Module.Support.PrimeSpan.LinearMap
import StacksCheckRecall

@[expose] public section

noncomputable section

universe u v w

namespace LinearMap

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
variable {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M]
variable {N : Type w} [AddCommGroup N] [Module R N] [Module.Finite R N]

/- Lemma 42.68.41 (1): for equal-length prime-span filtrations of finite modules over a
Noetherian local ring, a linear map is injective exactly when its localization at the prime is
bijective. -/

/- Lemma 42.68.41 (2): if the map is injective and its localized image determinant differs
from the target determinant by `f`, then the cokernel length is the order of vanishing of `f`. -/

end LinearMap

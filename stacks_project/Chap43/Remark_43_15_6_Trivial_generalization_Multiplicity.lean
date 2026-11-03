/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Ideal.HilbertSamuel.Annihilator
public import ReasLib.RingTheory.Ideal.HilbertSamuel.Asymptotic

@[expose] public section

universe u v

namespace Ideal.HilbertSamuel

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
variable {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M]

/- Compatibility surface for degree-indexed multiplicity invariance. -/

/- Compatibility surface for the lower-degree Hilbert--Samuel polynomial decomposition. -/

end Ideal.HilbertSamuel

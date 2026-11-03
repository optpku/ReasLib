/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Tor.Independence
public import ReasLib.RingTheory.Ideal.HilbertSamuel.Annihilator
public import ReasLib.RingTheory.Ideal.HilbertSamuel.KoszulMultiplicity

@[expose] public section

open CategoryTheory
open scoped BigOperators

noncomputable section

universe u

namespace Ideal.HilbertSamuel

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
variable {M : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M]

end Ideal.HilbertSamuel

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Tor.Independence
public import ReasLib.RingTheory.Ideal.HilbertSamuel.Annihilator
public import ReasLib.RingTheory.Ideal.HilbertSamuel.KoszulMultiplicity

/-!
# Tor independence and Hilbert--Samuel multiplicity

This module re-exports Tor independence for pairs of modules, defined by the
vanishing of their positive-degree Tor groups. It also brings together
Hilbert--Samuel multiplicity, results on module support and annihilators,
and Koszul regularity.
-/

@[expose] public section

open CategoryTheory
open scoped BigOperators

noncomputable section

universe u

namespace Ideal.HilbertSamuel

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
variable {M : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M]

end Ideal.HilbertSamuel
